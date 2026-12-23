#define _POSIX_C_SOURCE 200809L
/*
 * Exact 2-Block (+Optional Apex) Circulant Exhaustive Enumerator (C99).
 *
 * Canonicalizes cross-block masks C up to cyclic shifts (necklaces in Z_k)
 * and block-A masks up to unit multipliers in Z_k^* / {+-1}, filters (A, C)
 * pairs by Goodman degree bounds and A-internal red/blue book constraints
 * (gating apex terms by has_ap), and tests all surviving pairs against all
 * symmetric B masks. Every hit is independently verified by verify_full().
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline int pop64(uint64_t x) { return __builtin_popcountll(x); }
static inline uint64_t rotl_k(uint64_t x, int d, int k, uint64_t mk) {
    return d == 0 ? (x & mk) : (((x << d) | (x >> (k - d))) & mk);
}
static inline int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

/* Build symmetric mask on 0..k-1 from half-mask (bits 0..half-1 correspond to d=1..half) */
static uint64_t sym_from_half(uint64_t hm, int k) {
    int half = k / 2;
    uint64_t S = 0ULL;
    for (int d = 1; d <= half; d++) {
        if ((hm >> (d - 1)) & 1ULL) {
            S |= (1ULL << d) | (1ULL << (k - d));
        }
    }
    return S;
}

static uint64_t mult_mask(uint64_t S, int u, int k) {
    uint64_t R = 0ULL;
    for (int d = 1; d < k; d++) {
        if ((S >> d) & 1ULL) R |= (1ULL << ((d * u) % k));
    }
    return R;
}

/* Exact full verification (independent of fast loop!) */
static int verify_full(int k, int m, int s, uint64_t A, uint64_t B, uint64_t C, int apex_mode) {
    int n = (apex_mode < 0) ? (2 * k) : (2 * k + 1);
    uint64_t adj[64];
    memset(adj, 0, sizeof(adj));
    for (int d = 1; d < k; d++) {
        if ((A >> d) & 1ULL) {
            for (int u = 0; u < k; u++) { int v = (u + d) % k; adj[u] |= 1ULL << v; adj[v] |= 1ULL << u; }
        }
        if ((B >> d) & 1ULL) {
            for (int u = 0; u < k; u++) { int v = (u + d) % k; adj[k + u] |= 1ULL << (k + v); adj[k + v] |= 1ULL << (k + u); }
        }
    }
    for (int d = 0; d < k; d++) {
        if ((C >> d) & 1ULL) {
            for (int u = 0; u < k; u++) { int v = k + (u + d) % k; adj[u] |= 1ULL << v; adj[v] |= 1ULL << u; }
        }
    }
    if (apex_mode >= 0) {
        int ap = 2 * k;
        if (apex_mode & 1) for (int u = 0; u < k; u++) { adj[ap] |= 1ULL << u; adj[u] |= 1ULL << ap; }
        if (apex_mode & 2) for (int u = 0; u < k; u++) { adj[ap] |= 1ULL << (k + u); adj[k + u] |= 1ULL << ap; }
    }
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int rcap = m - 1, bcap = s - 1, e = 0;
    for (int u = 0; u < n; u++) {
        uint64_t au = adj[u], bu = full ^ au ^ (1ULL << u);
        for (int v = u + 1; v < n; v++) {
            if ((au >> v) & 1ULL) {
                int cr = pop64(au & adj[v]);
                if (cr > rcap) e += cr - rcap;
            } else {
                uint64_t bv = full ^ adj[v] ^ (1ULL << v);
                int cb = pop64(bu & bv);
                if (cb > bcap) e += cb - bcap;
            }
        }
    }
    return e;
}

static void search_one(int k, int m, int s, int apex_mode, int only_dihedral) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    int N = (apex_mode < 0) ? (2 * k) : (2 * k + 1);
    int half = k / 2;
    uint64_t mk = (1ULL << k) - 1ULL;
    uint64_t mk_no0 = mk ^ 1ULL;
    int rcap = m - 1, bcap = s - 1;
    int apA = (apex_mode >= 0) ? (apex_mode & 1) : 0;
    int apB = (apex_mode >= 0) ? ((apex_mode >> 1) & 1) : 0;
    int has_ap = (apex_mode >= 0) ? 1 : 0;

    /* Goodman degree bounds on block A & B: */
    /* 3*N*(N-1)*(N - 2*(m+s) - 1) + sum (6*d - c0)^2 <= N*(s-m)^2 */
    long long rhs = (long long)N * (s - m) * (s - m) - 3LL * N * (N - 1) * (N - 2 * (m + s) - 1);
    long long c0 = 3LL * (N - 1) - (s - m);
    long long ap_term = 0;
    if (has_ap) {
        int dap = (apA ? k : 0) + (apB ? k : 0);
        ap_term = (6LL * dap - c0) * (6LL * dap - c0);
    }
    int d_min = 999, d_max = -1;
    for (int d = 0; d < N; d++) {
        if ((long long)k * (6LL * d - c0) * (6LL * d - c0) + ap_term <= rhs) {
            if (d < d_min) d_min = d;
            if (d > d_max) d_max = d;
        }
    }
    if (d_max < d_min) {
        printf("RESULT k=%d m=%d s=%d apex=%d dih=%d -> UNSAT (Goodman empty)\n", k, m, s, apex_mode, only_dihedral);
        return;
    }

    /* Precompute units in Z_k^* */
    int units[32], n_units = 0;
    for (int u = 1; u < k; u++) if (gcd_i(u, k) == 1) units[n_units++] = u;

    /* Collect ALL symmetric masks on k, plus canonical A masks under Z_k^* */
    int n_sym = 1 << half;
    uint64_t *all_S = malloc((size_t)n_sym * sizeof(uint64_t));
    uint8_t *all_deg = malloc((size_t)n_sym);
    uint8_t *all_cR = malloc((size_t)n_sym * 16);
    uint8_t *all_cB = malloc((size_t)n_sym * 16);
    int *canon_A = malloc((size_t)n_sym * sizeof(int));
    int n_canon_A = 0;

    for (int hm = 0; hm < n_sym; hm++) {
        uint64_t S = sym_from_half((uint64_t)hm, k);
        uint64_t Sn = mk_no0 ^ S;
        all_S[hm] = S;
        all_deg[hm] = (uint8_t)pop64(S);
        int ok_self = 1;
        for (int d = 1; d <= half; d++) {
            uint8_t cr = (uint8_t)pop64(S & rotl_k(S, d, k, mk));
            uint8_t cb = (uint8_t)pop64(Sn & rotl_k(Sn, d, k, mk));
            all_cR[hm * 16 + d] = cr;
            all_cB[hm * 16 + d] = cb;
            if ((S >> d) & 1ULL) {
                if (cr + apA > rcap) ok_self = 0;
            } else {
                if (cb + (has_ap ? (1 - apA) : 0) > bcap) ok_self = 0;
            }
        }
        /* Check canonical under Z_k^* */
        int is_can = 1;
        for (int ui = 0; ui < n_units; ui++) {
            uint64_t Sm = mult_mask(S, units[ui], k);
            if (Sm < S) { is_can = 0; break; }
        }
        if (is_can && ok_self) canon_A[n_canon_A++] = hm;
    }

    /* Group all_S indices by degree for fast B lookup */
    int b_cnt[32] = {0};
    int *b_by_deg[32];
    for (int hm = 0; hm < n_sym; hm++) b_cnt[all_deg[hm]]++;
    for (int dg = 0; dg < 32; dg++) { b_by_deg[dg] = malloc((size_t)(b_cnt[dg] + 1) * sizeof(int)); b_cnt[dg] = 0; }
    for (int hm = 0; hm < n_sym; hm++) {
        /* Pre-filter B against self bounds too */
        uint64_t S = all_S[hm];
        int ok = 1;
        for (int d = 1; d <= half; d++) {
            if ((S >> d) & 1ULL) {
                if (all_cR[hm * 16 + d] + apB > rcap) { ok = 0; break; }
            } else {
                if (all_cB[hm * 16 + d] + (has_ap ? (1 - apB) : 0) > bcap) { ok = 0; break; }
            }
        }
        if (ok) b_by_deg[all_deg[hm]][b_cnt[all_deg[hm]]++] = hm;
    }

    /* Enumerate shift-canonical C masks (C <= rotl(C, t) for 1 <= t < k) grouped by weight w = |C|,
     * retaining only weights w compatible with Goodman-feasible degrees d_A = |A| + w + apA.
     */
    int min_w = d_min - (k - 1) - apA; if (min_w < 0) min_w = 0;
    int max_w = d_max - apA; if (max_w > k) max_w = k;

    /* Check apex constraint if has_ap:
     *   if apA==1: apex~A[0] red -> common red = |A| + (apB ? |C| : 0) <= rcap!
     *   if apA==0: apex~A[0] blue -> common blue = (k-1-|A|) + (apB==0 ? k-|C| : 0) <= bcap!
     */
    uint64_t total_C = 1ULL << k;
    /* Store shift-canonical C masks by weight */
    uint32_t *c_by_w[32] = {0};
    int c_cap[32] = {0}, c_len[32] = {0};
    for (uint64_t C = 0; C < total_C; C++) {
        int w = pop64(C);
        if (w < min_w || w > max_w) continue;
        int is_can = 1;
        uint64_t r = C;
        for (int t = 1; t < k; t++) {
            r = ((r << 1) | (r >> (k - 1))) & mk;
            if (r < C) { is_can = 0; break; }
        }
        if (!is_can) continue;
        if (c_len[w] == c_cap[w]) {
            c_cap[w] = c_cap[w] ? c_cap[w] * 2 : 1024;
            c_by_w[w] = realloc(c_by_w[w], (size_t)c_cap[w] * sizeof(uint32_t));
        }
        c_by_w[w][c_len[w]++] = (uint32_t)C;
    }

    long long ac_survivors = 0;
    long long hits = 0;
    uint64_t hitA = 0, hitB = 0, hitC = 0;

    for (int ai = 0; ai < n_canon_A && !hits; ai++) {
        int hmA = canon_A[ai];
        uint64_t A = all_S[hmA];
        uint64_t An = mk_no0 ^ A;
        int degA_in = all_deg[hmA];

        /* Precompute max allowed C autocorrelation cCC[d] for each d=1..half! */
        int max_cCC[16];
        int min_cCC[16]; /* from blue bound: pop(Cn & rot(Cn,d)) = k - 2*w + cCC[d] <= bcap - cB_A - (has_ap*(1-apA)) */
        for (int d = 1; d <= half; d++) {
            if ((A >> d) & 1ULL) {
                max_cCC[d] = rcap - all_cR[hmA * 16 + d] - apA;
                min_cCC[d] = -999;
            } else {
                max_cCC[d] = 999;
                /* Since pop(Cn & rot(Cn,d)) = k - 2*w + cCC[d], the blue bound also yields an upper bound on cCC[d]. */
                min_cCC[d] = bcap - all_cB[hmA * 16 + d] - (has_ap ? (1 - apA) : 0);
            }
        }

        for (int dA = d_min; dA <= d_max && !hits; dA++) {
            int w = dA - degA_in - apA;
            if (w < min_w || w > max_w || c_len[w] == 0) continue;
            /* Check apex-A constraint */
            if (has_ap) {
                if (apA) { if (degA_in + (apB ? w : 0) > rcap) continue; }
                else     { if ((k - 1 - degA_in) + (apB ? 0 : (k - w)) > bcap) continue; }
            }
            /* Compute tightest upper bound ub_cCC[d] for this (A, w)! */
            int ub_cCC[16];
            int bad_w = 0;
            for (int d = 1; d <= half; d++) {
                if ((A >> d) & 1ULL) ub_cCC[d] = max_cCC[d];
                else                 ub_cCC[d] = min_cCC[d] - k + 2 * w;
                if (ub_cCC[d] < 0) { bad_w = 1; break; }
            }
            if (bad_w) continue;

            /* Loop over shift-canonical C masks of weight w */
            uint32_t *clist = c_by_w[w];
            int cn = c_len[w];
            for (int ci = 0; ci < cn && !hits; ci++) {
                uint64_t C = (uint64_t)clist[ci];
                uint8_t cCC[16];
                int ok_ac = 1;
                for (int d = 1; d <= half; d++) {
                    int val = pop64(C & rotl_k(C, d, k, mk));
                    if (val > ub_cCC[d]) { ok_ac = 0; break; }
                    cCC[d] = (uint8_t)val;
                }
                if (!ok_ac) continue;
                ac_survivors++;

                /* Precompute Cr (reversed C) and A*C cross common neighbors! */
                uint64_t Cn = mk ^ C;
                uint64_t Cr = 0ULL;
                for (int j = 0; j < k; j++) {
                    int idx = (j == 0) ? 0 : (k - j);
                    if ((C >> idx) & 1ULL) Cr |= (1ULL << j);
                }
                uint64_t Crn = mk ^ Cr;
                /* For each cross shift j in 0..k-1, A[u]~B[j] iff (j - u) mod k in C iff u in rotl(Cr, j).
                 * Thus common red neighbors in A for (A[0], B[j]) equal pop(A & rotl(Cr, j)).
                 */
                uint8_t crossA_R[32], crossA_B[32];
                for (int j = 0; j < k; j++) {
                    if ((C >> j) & 1ULL) {
                        crossA_R[j] = (uint8_t)(pop64(A & rotl_k(Cr, j, k, mk)) + (has_ap && apA && apB ? 1 : 0));
                    } else {
                        crossA_B[j] = (uint8_t)(pop64(An & rotl_k(Crn, j, k, mk)) + (has_ap && !apA && !apB ? 1 : 0));
                    }
                }

                /* Now test candidate B masks! */
                if (only_dihedral) {
                    /* In D_k, B == A! Just test hmB = hmA directly! */
                    uint64_t B = A, Bn = An;
                    int ok_b = 1;
                    for (int j = 0; j < k; j++) {
                        if ((C >> j) & 1ULL) {
                            int cr = crossA_R[j] + pop64(C & rotl_k(B, j, k, mk));
                            if (cr > rcap) { ok_b = 0; break; }
                        } else {
                            int cb = crossA_B[j] + pop64(Cn & rotl_k(Bn, j, k, mk));
                            if (cb > bcap) { ok_b = 0; break; }
                        }
                    }
                    if (ok_b) {
                        int ev = verify_full(k, m, s, A, B, C, apex_mode);
                        if (ev == 0) { hits++; hitA = A; hitB = B; hitC = C; }
                    }
                    continue;
                }

                /* General 2-block: loop over Goodman-feasible dB */
                for (int dB = d_min; dB <= d_max && !hits; dB++) {
                    /* Goodman joint check */
                    long long gsum = (long long)k * (6LL * dA - c0) * (6LL * dA - c0)
                                   + (long long)k * (6LL * dB - c0) * (6LL * dB - c0) + ap_term;
                    if (gsum > rhs) continue;
                    int degB_in = dB - w - apB;
                    if (degB_in < 0 || degB_in >= k) continue;
                    if (has_ap) {
                        if (apB) { if (degB_in + (apA ? w : 0) > rcap) continue; }
                        else     { if ((k - 1 - degB_in) + (apA ? 0 : (k - w)) > bcap) continue; }
                    }
                    int *blist = b_by_deg[degB_in];
                    int bn = b_cnt[degB_in];
                    for (int bi = 0; bi < bn; bi++) {
                        int hmB = blist[bi];
                        uint64_t B = all_S[hmB];
                        int ok_b = 1;
                        /* 1. B-internal book checks (using already-computed cCC[d]!) */
                        for (int d = 1; d <= half; d++) {
                            if ((B >> d) & 1ULL) {
                                if (all_cR[hmB * 16 + d] + cCC[d] + apB > rcap) { ok_b = 0; break; }
                            } else {
                                int cb_c = k - 2 * w + cCC[d];
                                if (all_cB[hmB * 16 + d] + cb_c + (has_ap ? (1 - apB) : 0) > bcap) { ok_b = 0; break; }
                            }
                        }
                        if (!ok_b) continue;
                        /* 2. Cross-block book checks for j=0..k-1:
                         *    A[0]~B[v] (v in C) and B[j]~B[v] (v in rotl(B, j)) -> common red in B = pop(C & rotl(B, j))!
                         *    Blue common in B = pop(Cn & rotl(Bn, j))! */
                        uint64_t Bn = mk_no0 ^ B;
                        for (int j = 0; j < k; j++) {
                            if ((C >> j) & 1ULL) {
                                if (crossA_R[j] + pop64(C & rotl_k(B, j, k, mk)) > rcap) { ok_b = 0; break; }
                            } else {
                                if (crossA_B[j] + pop64(Cn & rotl_k(Bn, j, k, mk)) > bcap) { ok_b = 0; break; }
                            }
                        }
                        if (ok_b) {
                            int ev = verify_full(k, m, s, A, B, C, apex_mode);
                            if (ev == 0) { hits++; hitA = A; hitB = B; hitC = C; break; }
                        }
                    }
                }
            }
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    if (hits) {
        printf("HIT!! k=%d m=%d s=%d apex=%d dih=%d A=%llu B=%llu C=%llu (ac_surv=%lld, %.2fs)\n",
               k, m, s, apex_mode, only_dihedral,
               (unsigned long long)hitA, (unsigned long long)hitB, (unsigned long long)hitC, ac_survivors, dt);
    } else {
        printf("EXHAUSTIVE_UNSAT k=%d m=%d s=%d apex=%d dih=%d (canonA=%d, ac_surv=%lld, %.2fs)\n",
               k, m, s, apex_mode, only_dihedral, n_canon_A, ac_survivors, dt);
    }
    fflush(stdout);

    free(all_S); free(all_deg); free(all_cR); free(all_cB); free(canon_A);
    for (int dg = 0; dg < 32; dg++) free(b_by_deg[dg]);
    for (int w = 0; w < 32; w++) free(c_by_w[w]);
}

int main(int argc, char **argv) {
    if (argc >= 6) {
        search_one(atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]));
        return 0;
    }
    /* Positive self-test on known (B_4, B_6)-free 2xZ_10 witness at N=20. */
    printf("=== SELF-TEST: B(4,6)@20 (2xZ10) MUST BE HIT ===\n");
    search_one(10, 4, 6, -1, 0);
    /* Exhaustive sweeps of ALL 2-block / dihedral / 1+2-block open book targets! */
    printf("=== EXHAUSTIVE 2-BLOCK / DIHEDRAL / 1+2-BLOCK SWEEP ===\n");
    search_one(19, 7, 12, -1, 0);   /* B(7,12)@38 2xZ19 */
    search_one(19, 8, 11, -1, 0);   /* B(8,11)@38 2xZ19 */
    search_one(18, 6, 12, -1, 0);   /* B(6,12)@36 2xZ18 */
    search_one(23, 9, 14, -1, 1);   /* B(9,14)@46 D23 */
    search_one(23, 9, 14, -1, 0);   /* B(9,14)@46 2xZ23 (ALL 45 VARS!!) */
    for (int ap = 0; ap < 4; ap++) search_one(15, 4, 12, ap, 0); /* B(4,12)@31 1+2xZ15 */
    for (int ap = 0; ap < 4; ap++) search_one(16, 4, 13, ap, 0); /* B(4,13)@33 1+2xZ16 */
    return 0;
}
