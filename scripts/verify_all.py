#!/usr/bin/env python3
"""Standalone zero-external-dependency verifier for the unified 3-part Ramsey archive (v1.1.0).

Runs cleanly inside a scrubbed environment (env -i PATH=/usr/bin:/bin python3 -B [-OO] scripts/verify_all.py)
with zero Python `assert` statements (all checks fail closed via RuntimeError even under -OO):
  1. Verifies EVERY entry in SHA256SUMS against all non-SHA256SUMS files in the archive,
     plus every receipt and generator SHA-256 digest pinned in receipts/verification_receipt.json.
  2. Decodes all 9 C4-Book graph6 witnesses and confirms strict raw ASCII (63..126 + single LF) and canonical round-trip.
  3. Verifies every witness via TWO independent implementations (bitwise mask intersection
     and explicit triple-loop counting).
  4. Confirms 1-page-stronger negative controls fail on every witness where max blue pages = s - 1.
  5. Confirms targeted single-edge mutant rejection on every witness.
  6. Validates both distinct-encoding cake_lpr UNSAT receipts (Encoding 1 & Encoding 2, including all
     8 exhaustive L4Cube tags and non-null unit clauses / digests) for R(C_4, B_21)=32, AND regenerates
     all 37 DIMACS CNF files in memory via scripts/c4_b21_cnf_generators.py to confirm 37/37 exact
     byte-for-byte cnf_sha256 parity with both receipts!
  7. Validates receipts/exact_2block_nonexistence_receipt.json (1 self-test HIT + 13 UNSAT configurations).
  8. Audits all 79 Lean 4 source files for zero sorry/admit/native_decide/custom axioms.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c4_b21_cnf_generators as cnfgen  # noqa: E402


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append(src[i])
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def decode_graph6(raw: str) -> tuple[int, list[int], list[list[int]]]:
    if not raw or any(ord(ch) < 63 or ord(ch) > 126 for ch in raw):
        raise ValueError(f"Non-graph6 character in record: {raw!r}")
    vals = [ord(ch) - 63 for ch in raw]
    if vals[0] == 63:
        n = (vals[1] << 12) | (vals[2] << 6) | vals[3]
        pos = 4
    else:
        n = vals[0]
        pos = 1
    bits: list[int] = []
    for v in vals[pos:]:
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    masks = [0] * n
    mat = [[0] * n for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
                mat[i][j] = 1
                mat[j][i] = 1
            idx += 1
    return n, masks, mat


def encode_graph6(n: int, masks: list[int]) -> str:
    out: list[str] = []
    if n < 63:
        out.append(chr(n + 63))
    else:
        out.append(chr(126))
        out.append(chr(((n >> 12) & 63) + 63))
        out.append(chr(((n >> 6) & 63) + 63))
        out.append(chr((n & 63) + 63))
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append((masks[i] >> j) & 1)
    while len(bits) % 6 != 0:
        bits.append(0)
    for k in range(0, len(bits), 6):
        acc = 0
        for b in bits[k : k + 6]:
            acc = (acc << 1) | b
        out.append(chr(acc + 63))
    return "".join(out)


def verify_c4_bitwise(n: int, masks: list[int], s: int) -> tuple[bool, int, int, int]:
    all_bits = (1 << n) - 1
    max_r = 0
    max_b = 0
    edges = sum(x.bit_count() for x in masks) // 2
    for u in range(n):
        non_u = all_bits ^ masks[u] ^ (1 << u)
        for v in range(u + 1, n):
            cr = (masks[u] & masks[v]).bit_count()
            if cr > max_r:
                max_r = cr
            if not ((masks[u] >> v) & 1):
                non_v = all_bits ^ masks[v] ^ (1 << v)
                cb = (non_u & non_v).bit_count()
                if cb > max_b:
                    max_b = cb
    return (max_r <= 1 and max_b <= s - 1), edges, max_r, max_b


def verify_c4_triple_loop(n: int, mat: list[list[int]], s: int) -> tuple[bool, int, int, int]:
    max_r = 0
    max_b = 0
    edges = 0
    for u in range(n):
        ru = mat[u]
        for v in range(u + 1, n):
            rv = mat[v]
            if ru[v]:
                edges += 1
            cr = 0
            cb = 0
            for w in range(n):
                if w == u or w == v:
                    continue
                if ru[w] and rv[w]:
                    cr += 1
                elif (not ru[w]) and (not rv[w]):
                    cb += 1
            if cr > max_r:
                max_r = cr
            if (not ru[v]) and cb > max_b:
                max_b = cb
    return (max_r <= 1 and max_b <= s - 1), edges, max_r, max_b


def verify_single_edge_mutant(n: int, masks: list[int], s: int) -> bool:
    for u in range(n):
        for v in range(u + 1, n):
            if not ((masks[u] >> v) & 1):
                m2 = list(masks)
                m2[u] |= 1 << v
                m2[v] |= 1 << u
                ok, _, _, _ = verify_c4_bitwise(n, m2, s)
                if not ok:
                    return True
    return False


PINNED_WITNESS_IDS = (
    ("c4_b21_n31", 21, 31, 90),
    ("c4_b35_n47", 35, 47, 142),
    ("c4_b36_n48", 36, 48, 145),
    ("c4_b37_n50", 37, 50, 173),
    ("c4_b41_n55", 41, 55, 200),
    ("c4_b44_n58", 44, 58, 212),
    ("c4_b45_n59", 45, 59, 220),
    ("c4_b46_n60", 46, 60, 228),
    ("c4_b210_n240", 210, 240, 1800),
)


def main() -> int:
    root = Path(__file__).resolve().parent.parent

    # 0. Verify EVERY SHA256SUMS entry against the live file tree (complete bijection)
    sha_file = root / "SHA256SUMS"
    _require(sha_file.is_file() and not sha_file.is_symlink(), "Missing SHA256SUMS")
    sha_entries: dict[str, str] = {}
    for line in sha_file.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        _require(len(parts) == 2 and len(parts[0]) == 64, f"Malformed SHA256SUMS line: {line!r}")
        sha_entries[parts[1]] = parts[0]
    actual_rels = sorted(
        p.relative_to(root).as_posix()
        for p in root.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
    )
    _require(
        sorted(sha_entries.keys()) == actual_rels,
        f"SHA256SUMS file-set mismatch: {len(sha_entries)} listed vs {len(actual_rels)} on disk",
    )
    for rel, expected in sha_entries.items():
        fp = root / rel
        _require(fp.is_file() and not fp.is_symlink(), f"Missing or symlink archive file: {rel}")
        _require(sha256_file(fp) == expected, f"SHA256SUMS mismatch for {rel}")

    w_man = json.loads((root / "receipts/witness_manifest.json").read_text(encoding="utf-8"))
    v_rec = json.loads((root / "receipts/verification_receipt.json").read_text(encoding="utf-8"))

    # 0b. Verify pinned lakefile, receipt, enumerator, and CNF generator SHA-256 digests
    _require(
        sha256_file(root / "lakefile.lean") == v_rec.get("lakefile_sha256"),
        "Pinned lakefile_sha256 mismatch in verification_receipt.json",
    )
    _require(
        v_rec.get("counts", {}).get("part3_new_numerical_world_records") == 0,
        "Expected part3_new_numerical_world_records == 0 in verification_receipt.json",
    )
    pinned_receipts = v_rec.get("receipt_sha256s", {})
    req_receipt_keys = (
        "receipts/witness_manifest.json",
        "receipts/c4_b21_enc1_unsat_receipt.json",
        "receipts/c4_b21_enc2_dual_receipt.json",
        "receipts/exact_2block_nonexistence_receipt.json",
        "scripts/exact_2block_enum.c",
        "scripts/c4_b21_cnf_generators.py",
    )
    for rk in req_receipt_keys:
        _require(rk in pinned_receipts, f"Missing pinned digest in verification_receipt.json: {rk}")
        rp = root / rk
        _require(rp.is_file() and not rp.is_symlink(), f"Missing pinned file: {rk}")
        _require(sha256_file(rp) == pinned_receipts[rk], f"Pinned digest mismatch for {rk}")

    # 1. Dual-verify all 9 pinned C4-Book graph6 witnesses + negative controls + single-edge mutants
    witnesses = w_man["witnesses"]
    _require(len(witnesses) == 9, f"Expected 9 witnesses, found {len(witnesses)}")
    seen_tuples = []
    for w in witnesses:
        wp = root / w["path"]
        _require(wp.is_file() and not wp.is_symlink(), f"Missing or symlink witness file: {w['path']}")
        _require(sha256_file(wp) == w["sha256"], f"SHA mismatch for {w['path']}")
        raw_bytes = wp.read_bytes()
        _require(raw_bytes.endswith(b"\n") and raw_bytes.count(b"\n") == 1, f"Bad newline framing in {w['path']}")
        raw = raw_bytes[:-1].decode("ascii")
        n, masks, mat = decode_graph6(raw)
        _require(n == int(w["vertices"]), f"Vertex mismatch for {w['id']}")
        _require(encode_graph6(n, masks) == raw, f"Non-canonical graph6 round-trip for {w['id']}")
        s = int(w["s"])
        ok_b, e_b, mr_b, mb_b = verify_c4_bitwise(n, masks, s)
        ok_t, e_t, mr_t, mb_t = verify_c4_triple_loop(n, mat, s)
        _require(ok_b and ok_t, f"Witness verification failed for {w['id']}")
        _require((e_b, mr_b, mb_b) == (e_t, mr_t, mb_t), f"Dual checker disagreement for {w['id']}")
        _require(e_b == int(w["edges"]), f"Edge count mismatch for {w['id']}")
        seen_tuples.append((w["id"], s, n, e_b))
        if mb_b == s - 1:
            ok_neg, _, _, _ = verify_c4_bitwise(n, masks, s - 1)
            _require(not ok_neg, f"Negative control s-1 unexpectedly passed on {w['id']}")
        _require(verify_single_edge_mutant(n, masks, s), f"Single-edge mutant not rejected on {w['id']}")
    _require(tuple(seen_tuples) == PINNED_WITNESS_IDS, f"Pinned witness tuple mismatch: {seen_tuples}")

    # 2. Verify both distinct-encoding cake_lpr UNSAT receipts AND regenerate all 37 CNFs from source
    expected_tags = {"000", "001", "010", "011", "100", "101", "110", "111"}
    for rname in ("receipts/c4_b21_enc1_unsat_receipt.json", "receipts/c4_b21_enc2_dual_receipt.json"):
        rp = root / rname
        _require(rp.is_file(), f"Missing LRAT receipt: {rname}")
        rd = json.loads(rp.read_text(encoding="utf-8"))
        _require(rd.get("all_unsat_and_cake_lpr_verified") is True, f"LRAT receipt not verified: {rname}")
        _require(len(rd.get("subcases", [])) == 15, f"Expected 15 subcases in {rname}")
        _require(all(sc.get("cake_lpr_ok") is True for sc in rd["subcases"]), f"Unverified leaf in {rname}")
        if "enc2" in rname:
            l4 = [sc for sc in rd["subcases"] if sc.get("name") == "P3_K2_iso_m2_L4"]
            _require(len(l4) == 1, "Missing P3_K2_iso_m2_L4 in enc2 receipt")
            cubes = l4[0].get("cube_details", [])
            _require(len(cubes) == 8, f"Expected 8 L4 cubes in enc2 receipt, got {len(cubes)}")
            seen_tags = set()
            for c in cubes:
                tag = c.get("cube_tag")
                _require(isinstance(tag, str) and tag in expected_tags, f"Bad L4 cube_tag: {tag!r}")
                _require(isinstance(c.get("unit_clauses"), list) and len(c["unit_clauses"]) == 3, f"Bad unit_clauses for cube {tag}")
                _require(isinstance(c.get("lean_cube_assignment"), str) and "L4Cube" in c["lean_cube_assignment"], f"Bad lean_cube_assignment for cube {tag}")
                _require(isinstance(c.get("cnf_sha256"), str) and len(c["cnf_sha256"]) == 64, f"Missing cnf_sha256 for cube {tag}")
                _require(isinstance(c.get("lrat_sha256"), str) and len(c["lrat_sha256"]) == 64, f"Missing lrat_sha256 for cube {tag}")
                _require(c.get("cake_lpr_ok") is True, f"Unverified cube {tag}")
                seen_tags.add(tag)
            _require(seen_tags == expected_tags, f"Incomplete L4 cube tag set: {seen_tags}")

    c1, c2, c2_cubes = cnfgen.verify_all_cnf_digests(root)
    _require((c1, c2, c2_cubes) == (15, 14, 8), f"Unexpected regenerated CNF counts: {(c1, c2, c2_cubes)}")

    # 2b. Verify auxiliary C99 exact 2-block nonexistence receipt and source SHA-256
    c99_rec = json.loads((root / "receipts/exact_2block_nonexistence_receipt.json").read_text(encoding="utf-8"))
    _require(c99_rec.get("source_sha256") == sha256_file(root / "scripts/exact_2block_enum.c"), "C99 source SHA mismatch")
    _require(c99_rec.get("self_test_hit_ok") is True, "C99 self-test HIT missing")
    _require(c99_rec.get("unsat_symmetry_classes") == 13, f"Expected 13 C99 UNSAT configs, got {c99_rec.get('unsat_symmetry_classes')}")
    _require(c99_rec.get("open_book_targets_covered") == 6, "Expected 6 open Book targets in C99 receipt")

    # 3. Verify SHA-256 and pure-kernel hygiene of all 79 Lean source files
    lean_files = v_rec["lean_files"]
    _require(len(lean_files) == 79, f"Expected 79 staged Lean files, got {len(lean_files)}")
    for lf in lean_files:
        lp = root / lf["path"]
        _require(lp.is_file() and not lp.is_symlink(), f"Missing or symlink Lean file: {lf['path']}")
        _require(sha256_file(lp) == lf["sha256"], f"Lean SHA mismatch: {lf['path']}")
        code = strip_lean_comments(lp.read_text(encoding="utf-8", errors="ignore"))
        _require(not re.search(r"\bsorry\b", code), f"sorry found in {lf['path']}")
        _require(not re.search(r"\badmit\b", code), f"admit found in {lf['path']}")
        _require(not re.search(r"\bnative_decide\b", code), f"native_decide found in {lf['path']}")
        _require(not re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", code, re.M), f"custom axiom found in {lf['path']}")

    print(
        f"VERIFY_ALL_PASS: sha256sums={len(sha_entries)}/{len(sha_entries)}_ok "
        f"witnesses=9/9_dual_roundtrip_negctrl_mutant_ok "
        f"c4_b21_dual_cake_lpr=2x15_leaves_8_l4cubes_37_cnfs_regenerated_ok "
        f"c99_2block=13_unsat_configs_ok "
        f"lean_files={len(lean_files)}/79_zero_sorry_zero_native_decide"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
