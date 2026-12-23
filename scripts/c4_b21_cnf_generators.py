#!/usr/bin/env python3
"""Deterministic, zero-dependency DIMACS CNF generators for both SAT encodings of R(C_4, B_21) = 32.

Regenerates every CNF leaf whose SHA-256 digest and CaDiCaL/cake_lpr verification timing is archived in:
  - receipts/c4_b21_enc1_unsat_receipt.json (Encoding 1: 15 canonical leaves, Sinz sequential degree counters)
  - receipts/c4_b21_enc2_dual_receipt.json  (Encoding 2: 14 leaves + 8 exhaustive L4 cubes, direct 4-cycle
                                             clauses + reversed-order unary Totalizer degree counters)

Usage:
  python3 scripts/c4_b21_cnf_generators.py --verify-digests
  python3 scripts/c4_b21_cnf_generators.py --emit-dir /tmp/c4_b21_cnfs [--solve]
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import subprocess
import time
from pathlib import Path
from typing import Dict, Iterator, List, Optional, Tuple

N = 32

ALL_15_CASES_ENC1: List[Tuple[str, Dict]] = [
    ("P1_K1_m0_A",      dict(deg1_5=[6, 6, 6, 6, 6], edges_in_N0=[], sb_blocks_rem=False, k1_m0_special="A_edge_6_11")),
    ("P1_K1_m0_B",      dict(deg1_5=[6, 6, 6, 6, 6], edges_in_N0=[], sb_blocks_rem=False, k1_m0_special="B_no_edges_S31")),
    ("P1_K1_m1",        dict(deg1_5=[6, 6, 6, 6, 6], edges_in_N0=[(1, 2)])),
    ("P1_K1_m2",        dict(deg1_5=[6, 6, 6, 6, 6], edges_in_N0=[(1, 2), (3, 4)])),
    ("P2_K2_iso_m0",    dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[], forbid_k1=True)),
    ("P2_K2_iso_m1",    dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(2, 3)], forbid_k1=True)),
    ("P2_K2_e12_m0",    dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(1, 2)], forbid_k1=True)),
    ("P3_K2_iso_m2_L2", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(2, 3), (4, 5)], rem_deg5_indices=[], rem_L_edges=[], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_iso_m2_L4", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(2, 3), (4, 5)], rem_deg5_indices=[0, 1], rem_L_edges=[(0, 1)], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_iso_m2_L6", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(2, 3), (4, 5)], rem_deg5_indices=[0, 1, 2, 3], rem_L_edges=[(0, 1), (2, 3)], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_e12_m1_L2", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(1, 2), (3, 4)], rem_deg5_indices=[], rem_L_edges=[], force_B1_edges=[(6, 7)])),
    ("P3_K2_e12_m1_L4", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(1, 2), (3, 4)], rem_deg5_indices=[0, 1], rem_L_edges=[(0, 1)], force_B1_edges=[(6, 7)])),
    ("P3_K2_e12_m1_L6", dict(deg1_5=[5, 6, 6, 6, 6], edges_in_N0=[(1, 2), (3, 4)], rem_deg5_indices=[0, 1, 2, 3], rem_L_edges=[(0, 1), (2, 3)], force_B1_edges=[(6, 7)])),
    ("P4_K3_e12_m0_L6", dict(deg1_5=[5, 5, 6, 6, 6], edges_in_N0=[(1, 2)], rem_deg5_indices=[0, 1, 2], rem_L_edges=[(0, 1), (0, 2), (1, 2)])),
    ("P4_K3_e12_m1_L6", dict(deg1_5=[5, 5, 6, 6, 6], edges_in_N0=[(1, 2), (3, 4)], rem_deg5_indices=[0, 1, 2], rem_L_edges=[(0, 1), (0, 2), (1, 2)])),
]

ALL_15_CASES_ENC2: List[Tuple[str, Dict]] = [
    ("P1_K1_m0_A",      dict(deg1_5=[6, 6, 6, 6, 6], edges_N0=[], sb_blocks_rem=False, k1_m0_special="A_edge_6_11")),
    ("P1_K1_m0_B",      dict(deg1_5=[6, 6, 6, 6, 6], edges_N0=[], sb_blocks_rem=False, k1_m0_special="B_no_edges_S31")),
    ("P1_K1_m1",        dict(deg1_5=[6, 6, 6, 6, 6], edges_N0=[(1, 2)])),
    ("P1_K1_m2",        dict(deg1_5=[6, 6, 6, 6, 6], edges_N0=[(1, 2), (3, 4)])),
    ("P2_K2_iso_m0",    dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[], forbid_k1=True)),
    ("P2_K2_iso_m1",    dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(2, 3)], forbid_k1=True)),
    ("P2_K2_e12_m0",    dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(1, 2)], forbid_k1=True)),
    ("P3_K2_iso_m2_L2", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(2, 3), (4, 5)], rem_deg5=[], rem_L_edges=[], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_iso_m2_L4", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(2, 3), (4, 5)], rem_deg5=[0, 1], rem_L_edges=[(0, 1)], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_iso_m2_L6", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(2, 3), (4, 5)], rem_deg5=[0, 1, 2, 3], rem_L_edges=[(0, 1), (2, 3)], force_B1_edges=[(6, 7), (8, 9)])),
    ("P3_K2_e12_m1_L2", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(1, 2), (3, 4)], rem_deg5=[], rem_L_edges=[], force_B1_edges=[(6, 7)])),
    ("P3_K2_e12_m1_L4", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(1, 2), (3, 4)], rem_deg5=[0, 1], rem_L_edges=[(0, 1)], force_B1_edges=[(6, 7)])),
    ("P3_K2_e12_m1_L6", dict(deg1_5=[5, 6, 6, 6, 6], edges_N0=[(1, 2), (3, 4)], rem_deg5=[0, 1, 2, 3], rem_L_edges=[(0, 1), (2, 3)], force_B1_edges=[(6, 7)])),
    ("P4_K3_e12_m0_L6", dict(deg1_5=[5, 5, 6, 6, 6], edges_N0=[(1, 2)], rem_deg5=[0, 1, 2], rem_L_edges=[(0, 1), (0, 2), (1, 2)])),
    ("P4_K3_e12_m1_L6", dict(deg1_5=[5, 5, 6, 6, 6], edges_N0=[(1, 2), (3, 4)], rem_deg5=[0, 1, 2], rem_L_edges=[(0, 1), (0, 2), (1, 2)])),
]

L4_SPLIT_EDGES: List[Tuple[int, int]] = [(10, 26), (14, 26), (18, 26)]


class Enc1CNFBuilder:
    """Encoding 1: Sinz sequential degree counters and auxiliary common-neighbor variables."""

    def __init__(self) -> None:
        self.var_id: Dict[Tuple[int, int], int] = {}
        self.nv = 0
        self.clauses: List[List[int]] = []
        for i in range(N):
            for j in range(i + 1, N):
                self.ev(i, j)

    def ev(self, i: int, j: int) -> int:
        if i > j:
            i, j = j, i
        k = (i, j)
        v = self.var_id.get(k)
        if v is None:
            self.nv += 1
            v = self.nv
            self.var_id[k] = v
        return v

    def new_var(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, cl: List[int]) -> None:
        self.clauses.append(cl)

    def at_most_k(self, lits: List[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k == 0:
            for l in lits:
                self.add([-l])
            return
        if k == 1 and n <= 8:
            for a in range(n):
                for b in range(a + 1, n):
                    self.add([-lits[a], -lits[b]])
            return
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add([-lits[0], s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, n - 1):
            self.add([-lits[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-lits[i], -s[i - 1][k - 1]])
        self.add([-lits[n - 1], -s[n - 2][k - 1]])

    def deg_5_or_6_counter(self, v: int) -> int:
        lits = [self.ev(v, u) for u in range(N) if u != v]
        n = len(lits)
        k = 6
        s = [[self.new_var() for _ in range(k)] for _ in range(n)]
        self.add([-lits[0], s[0][0]])
        self.add([lits[0], -s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, n):
            self.add([-lits[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            self.add([lits[i], s[i - 1][0], -s[i][0]])
            for j in range(1, k):
                self.add([-s[i - 1][j], s[i][j]])
                self.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add([s[i - 1][j], lits[i], -s[i][j]])
                self.add([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
            self.add([-lits[i], -s[i - 1][5]])
        self.add([s[n - 1][4]])
        return s[n - 1][5]

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nv} {len(self.clauses)}"]
        lines.extend(" ".join(map(str, cl)) + " 0" for cl in self.clauses)
        return "\n".join(lines) + "\n"


def build_enc1_leaf(
    deg1_5: List[int],
    edges_in_N0: List[Tuple[int, int]],
    rem_deg5_indices: Optional[List[int]] = None,
    rem_L_edges: Optional[List[Tuple[int, int]]] = None,
    forbid_k1: bool = False,
    force_B1_edges: Optional[List[Tuple[int, int]]] = None,
    extra_edges: Optional[List[Tuple[int, int, bool]]] = None,
    sb_blocks_rem: bool = True,
    k1_m0_special: Optional[str] = None,
) -> Enc1CNFBuilder:
    cb = Enc1CNFBuilder()
    is6 = [cb.deg_5_or_6_counter(v) for v in range(N)]

    cb.add([-is6[0]])
    for j in range(1, 6):
        cb.add([cb.ev(0, j)])
    for j in range(6, N):
        cb.add([-cb.ev(0, j)])

    for idx, d in enumerate(deg1_5, start=1):
        cb.add([is6[idx]] if d == 6 else [-is6[idx]])

    eset = {tuple(sorted(e)) for e in edges_in_N0}
    for u in range(1, 6):
        for v in range(u + 1, 6):
            cb.add([cb.ev(u, v)] if (u, v) in eset else [-cb.ev(u, v)])

    cur = 6
    blocks: List[Tuple[int, List[int]]] = []
    for i in range(1, 6):
        d_in = sum(1 for u, v in eset if u == i or v == i)
        sz = deg1_5[i - 1] - 1 - d_in
        blk = list(range(cur, cur + sz))
        blocks.append((i, blk))
        cur += sz
        for w in range(6, N):
            if w in blk:
                cb.add([cb.ev(i, w)])
                cb.add([is6[w]])
            else:
                cb.add([-cb.ev(i, w)])
    rem = list(range(cur, N))
    bmap = {i: blk for i, blk in blocks}

    if rem_deg5_indices is not None:
        rem_L_set = {rem[off] for off in rem_deg5_indices}
        for v in rem:
            cb.add([-is6[v]] if v in rem_L_set else [is6[v]])
        rem_L_eset = {tuple(sorted((rem[a], rem[b]))) for a, b in (rem_L_edges or [])}
        rem_L_list = sorted(rem_L_set)
        for ia in range(len(rem_L_list)):
            for ib in range(ia + 1, len(rem_L_list)):
                u, v = rem_L_list[ia], rem_L_list[ib]
                cb.add([cb.ev(u, v)] if (u, v) in rem_L_eset else [-cb.ev(u, v)])
        for i in range(1, 6):
            if deg1_5[i - 1] == 5:
                for a in bmap[i]:
                    for u in rem_L_list:
                        cb.add([-cb.ev(a, u)])
    else:
        for idx in range(len(rem) - 1):
            cb.add([-is6[rem[idx]], is6[rem[idx + 1]]])
        if sum(1 for d in deg1_5 if d == 5) == 0 and rem:
            cb.add([-is6[rem[0]]])

    for u, v in eset:
        for a in bmap[u]:
            for b in bmap[v]:
                cb.add([-cb.ev(a, b)])
    for w in range(6, N):
        for i, blk in blocks:
            cb.at_most_k([cb.ev(w, a) for a in blk if a != w], 1)

    for u in range(N):
        for v in range(u + 1, N):
            euv = cb.ev(u, v)
            plits = []
            for w in range(N):
                if w == u or w == v:
                    continue
                p = cb.new_var()
                cb.add([-cb.ev(u, w), -cb.ev(v, w), p])
                cb.add([is6[u], is6[v], euv, -p])
                plits.append(p)
            cb.at_most_k(plits, 1)

    if forbid_k1 and rem_deg5_indices is None:
        for u in rem:
            nbr_l = []
            for v in rem:
                if v == u:
                    continue
                z = cb.new_var()
                cb.add([-z, cb.ev(u, v)])
                cb.add([-z, -is6[v]])
                nbr_l.append(z)
            cb.add([is6[u]] + nbr_l)

    b1_touched = False
    if force_B1_edges is not None:
        b1_touched = True
        b1_set = {tuple(sorted(e)) for e in force_B1_edges}
        blk1 = bmap[1]
        for ia in range(len(blk1)):
            for ib in range(ia + 1, len(blk1)):
                u, v = blk1[ia], blk1[ib]
                cb.add([cb.ev(u, v)] if (u, v) in b1_set else [-cb.ev(u, v)])

    if sb_blocks_rem and rem:
        for i, blk in blocks:
            if i == 1 and b1_touched:
                if len(blk) == 4 and len(force_B1_edges or []) == 2:
                    for a in blk[1:]:
                        cb.add([-cb.ev(rem[0], a)])
                    if len(rem) >= 2:
                        cb.add([-cb.ev(rem[1], blk[3])])
                continue
            for a in blk[1:]:
                cb.add([-cb.ev(rem[0], a)])
            if len(rem) >= 2:
                for a in blk[2:]:
                    cb.add([-cb.ev(rem[1], a)])
            if len(rem) >= 3:
                for a in blk[3:]:
                    cb.add([-cb.ev(rem[2], a)])

    if k1_m0_special is not None:
        blks5 = [bmap[i] for i in range(1, 6)]
        s31 = [blk[0] for blk in blks5]
        for w in range(6, 31):
            cb.add([cb.ev(31, w)] if w in s31 else [-cb.ev(31, w)])
        for blk in blks5:
            for ia in range(5):
                for ib in range(ia + 1, 5):
                    is_e = (ia == 1 and ib == 2) or (ia == 3 and ib == 4)
                    cb.add([cb.ev(blk[ia], blk[ib])] if is_e else [-cb.ev(blk[ia], blk[ib])])
        if k1_m0_special == "A_edge_6_11":
            for u, v, val in [(6, 11, True), (7, 12, True), (8, 14, True), (9, 13, True), (10, 15, True)]:
                cb.add([cb.ev(u, v)] if val else [-cb.ev(u, v)])
        elif k1_m0_special == "B_no_edges_S31":
            for ia in range(5):
                for ib in range(ia + 1, 5):
                    cb.add([-cb.ev(s31[ia], s31[ib])])
            for u, v, val in [(6, 12, True), (7, 11, True)]:
                cb.add([cb.ev(u, v)] if val else [-cb.ev(u, v)])

    if extra_edges:
        for u, v, val in extra_edges:
            cb.add([cb.ev(u, v)] if val else [-cb.ev(u, v)])

    return cb


class Enc2TotalizerCNF:
    """Encoding 2: direct 4-cycle clauses and reversed-order unary Totalizer degree counters."""

    def __init__(self) -> None:
        self.nv = 0
        self.edge: Dict[Tuple[int, int], int] = {}
        self.clauses: List[List[int]] = []
        for i in range(N - 1, -1, -1):
            for j in range(N - 1, i, -1):
                self.nv += 1
                self.edge[(i, j)] = self.nv

    def ev(self, i: int, j: int) -> int:
        return self.edge[(i, j) if i < j else (j, i)]

    def nv_new(self) -> int:
        self.nv += 1
        return self.nv

    def totalizer_up_to(self, lits: List[int], ub: int) -> List[int]:
        if len(lits) == 1:
            return [lits[0]]
        mid = len(lits) // 2
        L = self.totalizer_up_to(lits[:mid], ub)
        R = self.totalizer_up_to(lits[mid:], ub)
        m = min(len(L) + len(R), ub + 1)
        O = [self.nv_new() for _ in range(m)]
        nL, nR = len(L), len(R)
        for a in range(nL + 1):
            for b in range(nR + 1):
                s = a + b
                if 1 <= s <= m:
                    cl = [O[s - 1]]
                    if a >= 1:
                        cl.append(-L[a - 1])
                    if b >= 1:
                        cl.append(-R[b - 1])
                    self.clauses.append(cl)
                if s < m:
                    cl = [-O[s]]
                    if a < nL:
                        cl.append(L[a])
                    if b < nR:
                        cl.append(R[b])
                    self.clauses.append(cl)
        return O

    def deg_5_or_6(self, v: int) -> int:
        lits = [self.ev(v, u) for u in range(N - 1, -1, -1) if u != v]
        o = self.totalizer_up_to(lits, 6)
        self.clauses.append([o[4]])
        self.clauses.append([-o[6]])
        return o[5]

    def to_dimacs(self, extra_units: Optional[List[int]] = None) -> str:
        ncls = len(self.clauses) + (len(extra_units) if extra_units else 0)
        lines = [f"p cnf {self.nv} {ncls}"]
        lines.extend(" ".join(map(str, cl)) + " 0" for cl in self.clauses)
        if extra_units:
            lines.extend(f"{u} 0" for u in extra_units)
        return "\n".join(lines) + "\n"


def build_enc2_leaf(
    deg1_5: List[int],
    edges_N0: List[Tuple[int, int]],
    rem_deg5: Optional[List[int]] = None,
    rem_L_edges: Optional[List[Tuple[int, int]]] = None,
    forbid_k1: bool = False,
    force_B1_edges: Optional[List[Tuple[int, int]]] = None,
    sb_blocks_rem: bool = True,
    k1_m0_special: Optional[str] = None,
) -> Enc2TotalizerCNF:
    c = Enc2TotalizerCNF()
    is6 = [c.deg_5_or_6(v) for v in range(N)]

    c.clauses.append([-is6[0]])
    for j in range(1, 6):
        c.clauses.append([c.ev(0, j)])
    for j in range(6, N):
        c.clauses.append([-c.ev(0, j)])

    for idx, d in enumerate(deg1_5, start=1):
        c.clauses.append([is6[idx]] if d == 6 else [-is6[idx]])
    eset = {tuple(sorted(e)) for e in edges_N0}
    for u in range(1, 6):
        for v in range(u + 1, 6):
            c.clauses.append([c.ev(u, v)] if (u, v) in eset else [-c.ev(u, v)])

    cur = 6
    blocks: List[Tuple[int, List[int]]] = []
    for i in range(1, 6):
        din = sum(1 for u, v in eset if u == i or v == i)
        sz = deg1_5[i - 1] - 1 - din
        blk = list(range(cur, cur + sz))
        blocks.append((i, blk))
        cur += sz
        for w in range(6, N):
            if w in blk:
                c.clauses.append([c.ev(i, w)])
                c.clauses.append([is6[w]])
            else:
                c.clauses.append([-c.ev(i, w)])
    rem = list(range(cur, N))
    bmap = {i: blk for i, blk in blocks}

    if rem_deg5 is not None:
        rL = {rem[off] for off in rem_deg5}
        for v in rem:
            c.clauses.append([-is6[v]] if v in rL else [is6[v]])
        rLe = {tuple(sorted((rem[a], rem[b]))) for a, b in (rem_L_edges or [])}
        rLl = sorted(rL)
        for ia in range(len(rLl)):
            for ib in range(ia + 1, len(rLl)):
                u, v = rLl[ia], rLl[ib]
                c.clauses.append([c.ev(u, v)] if (u, v) in rLe else [-c.ev(u, v)])
        for i in range(1, 6):
            if deg1_5[i - 1] == 5:
                for a in bmap[i]:
                    for u in rLl:
                        c.clauses.append([-c.ev(a, u)])
    else:
        for idx in range(len(rem) - 1):
            c.clauses.append([-is6[rem[idx]], is6[rem[idx + 1]]])
        if sum(1 for d in deg1_5 if d == 5) == 0 and rem:
            c.clauses.append([-is6[rem[0]]])

    for a in range(N):
        for b in range(a + 1, N):
            for cc in range(b + 1, N):
                for d in range(cc + 1, N):
                    c.clauses.append([-c.ev(a, b), -c.ev(b, cc), -c.ev(cc, d), -c.ev(d, a)])
                    c.clauses.append([-c.ev(a, b), -c.ev(b, d), -c.ev(d, cc), -c.ev(cc, a)])
                    c.clauses.append([-c.ev(a, cc), -c.ev(cc, b), -c.ev(b, d), -c.ev(d, a)])

    for u in range(N):
        for v in range(u + 1, N):
            euv = c.ev(u, v)
            for w in range(N):
                if w == u or w == v:
                    continue
                c.clauses.append([is6[u], is6[v], euv, -c.ev(u, w), -c.ev(v, w)])

    if forbid_k1 and rem_deg5 is None:
        for u in rem:
            nbr_l = []
            for v in rem:
                if v == u:
                    continue
                z = c.nv_new()
                c.clauses.append([-z, c.ev(u, v)])
                c.clauses.append([-z, -is6[v]])
                nbr_l.append(z)
            c.clauses.append([is6[u]] + nbr_l)

    b1_touched = False
    if force_B1_edges is not None:
        b1_touched = True
        b1s = {tuple(sorted(e)) for e in force_B1_edges}
        blk1 = bmap[1]
        for ia in range(len(blk1)):
            for ib in range(ia + 1, len(blk1)):
                u, v = blk1[ia], blk1[ib]
                c.clauses.append([c.ev(u, v)] if (u, v) in b1s else [-c.ev(u, v)])

    if sb_blocks_rem and rem:
        for i, blk in blocks:
            if i == 1 and b1_touched:
                if len(blk) == 4 and len(force_B1_edges or []) == 2:
                    for a in blk[1:]:
                        c.clauses.append([-c.ev(rem[0], a)])
                    if len(rem) >= 2:
                        c.clauses.append([-c.ev(rem[1], blk[3])])
                continue
            for a in blk[1:]:
                c.clauses.append([-c.ev(rem[0], a)])
            if len(rem) >= 2:
                for a in blk[2:]:
                    c.clauses.append([-c.ev(rem[1], a)])
            if len(rem) >= 3:
                for a in blk[3:]:
                    c.clauses.append([-c.ev(rem[2], a)])

    if k1_m0_special is not None:
        blks5 = [bmap[i] for i in range(1, 6)]
        s31 = [blk[0] for blk in blks5]
        for w in range(6, 31):
            c.clauses.append([c.ev(31, w)] if w in s31 else [-c.ev(31, w)])
        for blk in blks5:
            for ia in range(5):
                for ib in range(ia + 1, 5):
                    is_e = (ia == 1 and ib == 2) or (ia == 3 and ib == 4)
                    c.clauses.append([c.ev(blk[ia], blk[ib])] if is_e else [-c.ev(blk[ia], blk[ib])])
        if k1_m0_special == "A_edge_6_11":
            for u, v, val in [(6, 11, True), (7, 12, True), (8, 14, True), (9, 13, True), (10, 15, True)]:
                c.clauses.append([c.ev(u, v)] if val else [-c.ev(u, v)])
        elif k1_m0_special == "B_no_edges_S31":
            for ia in range(5):
                for ib in range(ia + 1, 5):
                    c.clauses.append([-c.ev(s31[ia], s31[ib])])
            for u, v, val in [(6, 12, True), (7, 11, True)]:
                c.clauses.append([c.ev(u, v)] if val else [-c.ev(u, v)])
    return c


def verify_all_cnf_digests(root: Path) -> Tuple[int, int, int]:
    """Regenerate every Enc1, Enc2, and Enc2-L4-cube CNF and verify byte-exact SHA-256 matches."""
    r1 = json.loads((root / "receipts/c4_b21_enc1_unsat_receipt.json").read_text(encoding="utf-8"))
    r2 = json.loads((root / "receipts/c4_b21_enc2_dual_receipt.json").read_text(encoding="utf-8"))

    r1_map = {sc["name"]: sc["cnf_sha256"] for sc in r1["subcases"]}
    r2_map = {sc["name"]: sc for sc in r2["subcases"]}

    c1 = 0
    for name, kw in ALL_15_CASES_ENC1:
        dimacs = build_enc1_leaf(**kw).to_dimacs().encode("utf-8")
        got = hashlib.sha256(dimacs).hexdigest()
        exp = r1_map.get(name)
        if got != exp:
            raise RuntimeError(f"Enc1 CNF SHA-256 mismatch for {name}: got={got} expected={exp}")
        c1 += 1

    c2 = 0
    c2_cubes = 0
    for name, kw in ALL_15_CASES_ENC2:
        cnf = build_enc2_leaf(**kw)
        sc = r2_map[name]
        if name == "P3_K2_iso_m2_L4":
            split_vars = [cnf.ev(u, v) for u, v in L4_SPLIT_EDGES]
            cube_map = {cd["cube_tag"]: cd for cd in sc["cube_details"]}
            for bits in itertools.product([0, 1], repeat=3):
                tag = "".join(str(b) for b in bits)
                units = [v if b == 1 else -v for v, b in zip(split_vars, bits)]
                cd = cube_map[tag]
                if cd["unit_clauses"] != units:
                    raise RuntimeError(f"Enc2 L4 cube {tag} unit mismatch: {units} vs {cd['unit_clauses']}")
                dimacs = cnf.to_dimacs(extra_units=units).encode("utf-8")
                got = hashlib.sha256(dimacs).hexdigest()
                if got != cd["cnf_sha256"]:
                    raise RuntimeError(f"Enc2 L4 cube {tag} SHA-256 mismatch: got={got} expected={cd['cnf_sha256']}")
                c2_cubes += 1
        else:
            dimacs = cnf.to_dimacs().encode("utf-8")
            got = hashlib.sha256(dimacs).hexdigest()
            exp = sc["cnf_sha256"]
            if got != exp:
                raise RuntimeError(f"Enc2 CNF SHA-256 mismatch for {name}: got={got} expected={exp}")
            c2 += 1

    return c1, c2, c2_cubes


def emit_and_optionally_solve(out_dir: Path, solve: bool) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    cadical = os.environ.get("CADICAL", "cadical")
    cake_lpr = os.environ.get("CAKE_LPR", "cake_lpr")

    def _run(cnf_path: Path) -> None:
        if not solve:
            return
        lrat_path = cnf_path.with_suffix(".lrat")
        t0 = time.time()
        r = subprocess.run([cadical, "--lrat", "--no-binary", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        if r.returncode != 20:
            raise RuntimeError(f"CaDiCaL failed on {cnf_path.name}: rc={r.returncode}")
        ck = subprocess.run([cake_lpr, str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        if ck.returncode != 0 or "VERIFIED UNSAT" not in ck.stdout:
            raise RuntimeError(f"cake_lpr failed on {cnf_path.name}: rc={ck.returncode}")
        print(f"VERIFIED UNSAT: {cnf_path.name} ({time.time() - t0:.2f}s)", flush=True)

    for name, kw in ALL_15_CASES_ENC1:
        p = out_dir / f"{name}.enc1.cnf"
        p.write_text(build_enc1_leaf(**kw).to_dimacs(), encoding="utf-8")
        _run(p)

    for name, kw in ALL_15_CASES_ENC2:
        cnf = build_enc2_leaf(**kw)
        if name == "P3_K2_iso_m2_L4":
            split_vars = [cnf.ev(u, v) for u, v in L4_SPLIT_EDGES]
            for bits in itertools.product([0, 1], repeat=3):
                tag = "".join(str(b) for b in bits)
                units = [v if b == 1 else -v for v, b in zip(split_vars, bits)]
                p = out_dir / f"{name}_cube_{tag}.enc2.cnf"
                p.write_text(cnf.to_dimacs(extra_units=units), encoding="utf-8")
                _run(p)
        else:
            p = out_dir / f"{name}.enc2.cnf"
            p.write_text(cnf.to_dimacs(), encoding="utf-8")
            _run(p)


def main() -> int:
    ap = argparse.ArgumentParser(description="Deterministic CNF generators for R(C_4, B_21) = 32.")
    ap.add_argument("--verify-digests", action="store_true", help="Regenerate all 37 CNFs and check SHA-256 digests.")
    ap.add_argument("--emit-dir", type=Path, help="Directory to write all 37 DIMACS CNF files.")
    ap.add_argument("--solve", action="store_true", help="With --emit-dir, solve with CaDiCaL --lrat and verify with cake_lpr.")
    args = ap.parse_args()
    if args.solve and not args.emit_dir:
        ap.error("--solve requires --emit-dir")
    root = Path(__file__).resolve().parent.parent
    if args.verify_digests:
        c1, c2, c2_cubes = verify_all_cnf_digests(root)
        print(f"CNF_DIGESTS_EXACT_MATCH: enc1={c1}/15 enc2={c2}/14 enc2_l4_cubes={c2_cubes}/8 (37/37 byte-identical)")
    if args.emit_dir:
        emit_and_optionally_solve(args.emit_dir, args.solve)
    if not args.verify_digests and not args.emit_dir:
        c1, c2, c2_cubes = verify_all_cnf_digests(root)
        print(f"CNF_DIGESTS_EXACT_MATCH: enc1={c1}/15 enc2={c2}/14 enc2_l4_cubes={c2_cubes}/8 (37/37 byte-identical)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
