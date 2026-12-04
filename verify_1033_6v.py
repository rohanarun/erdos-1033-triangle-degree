#!/usr/bin/env python3
"""
Standalone, zero-external-dependency exact rational verifier for the 6-vertex
Flag-Algebra SOS certificate of Erdős Problem #1033 (alpha = 1447/1000 = 1.447).
Uses ONLY Python's standard library (`json`, `fractions.Fraction`, `itertools`, `collections`).
Independently enumerates all 156 unlabeled 6-vertex graphs and verifies slack >= 0
in 100% exact Fraction arithmetic (0 floating-point operations).
"""
import json
from fractions import Fraction
from itertools import combinations, permutations
from collections import defaultdict

PAIRS4 = list(combinations(range(4), 2))
PAIRS5 = list(combinations(range(5), 2))
PAIRS6 = list(combinations(range(6), 2))

def canon_k(adj, k):
    degs = [sum(adj[i]) for i in range(k)]
    groups = defaultdict(list)
    for v, d in enumerate(degs):
        groups[d].append(v)
    ordered_groups = [groups[d] for d in sorted(groups.keys())]
    def gen_perms(gs):
        if not gs:
            yield ()
            return
        for p1 in permutations(gs[0]):
            for rest in gen_perms(gs[1:]):
                yield p1 + rest
    best = None
    pairs = list(combinations(range(k), 2))
    for p in gen_perms(ordered_groups):
        m = 0
        for idx, (i, j) in enumerate(pairs):
            if adj[p[i]][p[j]]:
                m |= (1 << idx)
        if best is None or m < best:
            best = m
    return best

def main():
    cert_path = "/Users/rohanarun/.gemini/antigravity/scratch/erdos-solver/work/comb/cert_1033_6v.json"
    with open(cert_path) as f:
        cert = json.load(f)

    alpha = Fraction(*cert["alpha"])
    lam0 = Fraction(*cert["lam0"])
    mus = [Fraction(*m) for m in cert["mus"]]
    sos_terms = [
        (t["type"], Fraction(*t["weight"]), [Fraction(*x) for x in t["vec"]])
        for t in cert["sos_terms"]
    ]
    assert lam0 >= 0
    assert all(m >= 0 for m in mus)
    assert all(w >= 0 for _, w, _ in sos_terms)

    # Enumerate all 156 unlabeled 6-vertex graphs
    g5 = {}
    for mask in range(1024):
        adj = [[0]*5 for _ in range(5)]
        for idx, (i, j) in enumerate(PAIRS5):
            if (mask >> idx) & 1: adj[i][j] = adj[j][i] = 1
        c = canon_k(adj, 5)
        if c not in g5: g5[c] = adj

    g6 = {}
    for adj5 in g5.values():
        for ext in range(32):
            adj = [row + [0] for row in adj5] + [[0]*6]
            for i in range(5):
                if (ext >> i) & 1: adj[i][5] = adj[5][i] = 1
            c = canon_k(adj, 6)
            if c not in g6: g6[c] = adj
    G_list = sorted(g6.keys())
    assert len(G_list) == 156

    g4_map = {}
    mask4_to_id = [0]*64
    mask4_is_canon = [False]*64
    for mask in range(64):
        adj = [[0]*4 for _ in range(4)]
        for idx, (i, j) in enumerate(PAIRS4):
            if (mask >> idx) & 1: adj[i][j] = adj[j][i] = 1
        c = canon_k(adj, 4)
        if c not in g4_map: g4_map[c] = len(g4_map)
        mask4_to_id[mask] = g4_map[c]
        if mask == c: mask4_is_canon[mask] = True

    pair_to_idx = {}
    idx_c = 0
    for a in range(4):
        for b in range(a, 4):
            pair_to_idx[(a, b)] = idx_c
            idx_c += 1

    Ms_den = [20, 180, 180] + [360]*11
    sos_nz = [(tidx, w, [(i, fv[i]) for i in range(len(fv)) if fv[i] != 0]) for tidx, w, fv in sos_terms]

    min_slack = None
    zero_count = 0
    for gi, mask in enumerate(G_list):
        adj = g6[mask]
        e_cnt = sum(adj[i][j] for i, j in PAIRS6)
        t_cnt = 0; w_sum = 0
        M0 = [[0]*4 for _ in range(4)]
        for a, b, c in combinations(range(6), 3):
            ec = adj[a][b] + adj[a][c] + adj[b][c]
            rem = [x for x in range(6) if x not in (a, b, c)]
            ec2 = adj[rem[0]][rem[1]] + adj[rem[0]][rem[2]] + adj[rem[1]][rem[2]]
            M0[ec][ec2] += 1
            if ec == 3:
                t_cnt += 1
                for other in rem:
                    w_sum += adj[a][other] + adj[b][other] + adj[c][other]

        h4 = [0]*11
        eh4 = [0]*11
        M4 = [[[0]*16 for _ in range(16)] for _ in range(11)]
        for sub4 in combinations(range(6), 4):
            m4 = 0
            for idx, (ii, jj) in enumerate(PAIRS4):
                if adj[sub4[ii]][sub4[jj]]: m4 |= (1 << idx)
            h4id = mask4_to_id[m4]
            h4[h4id] += 1
            rem = [x for x in range(6) if x not in sub4]
            if adj[rem[0]][rem[1]]: eh4[h4id] += 1
            u, v = rem[0], rem[1]
            for p4 in permutations(sub4):
                m4p = 0
                for idx, (ii, jj) in enumerate(PAIRS4):
                    if adj[p4[ii]][p4[jj]]: m4p |= (1 << idx)
                if not mask4_is_canon[m4p]: continue
                f1 = adj[p4[0]][u] + 2*adj[p4[1]][u] + 4*adj[p4[2]][u] + 8*adj[p4[3]][u]
                f2 = adj[p4[0]][v] + 2*adj[p4[1]][v] + 4*adj[p4[2]][v] + 8*adj[p4[3]][v]
                M4[h4id][f1][f2] += 1
                M4[h4id][f2][f1] += 1

        M2e = [[0]*20 for _ in range(20)]
        M2n = [[0]*20 for _ in range(20)]
        for v0 in range(6):
            for v1 in range(6):
                if v1 == v0: continue
                rem = [x for x in range(6) if x != v0 and x != v1]
                target = M2e if adj[v0][v1] else M2n
                for u, v in combinations(rem, 2):
                    other = [x for x in rem if x != u and x != v]
                    w, z = other[0], other[1]
                    a1 = adj[v0][u] + 2 * adj[v1][u]
                    b1 = adj[v0][v] + 2 * adj[v1][v]
                    f1 = adj[u][v] * 10 + pair_to_idx[(min(a1, b1), max(a1, b1))]
                    a2 = adj[v0][w] + 2 * adj[v1][w]
                    b2 = adj[v0][z] + 2 * adj[v1][z]
                    f2 = adj[w][z] * 10 + pair_to_idx[(min(a2, b2), max(a2, b2))]
                    target[f1][f2] += 1

        Ms = [M0, M2e, M2n] + M4

        lhs = Fraction(w_sum, 60) - alpha * Fraction(t_cnt, 20)
        rhs = lam0 * (Fraction(e_cnt, 15) - Fraction(1, 2))
        for h in range(11):
            if mus[h] != 0:
                rhs += mus[h] * (Fraction(eh4[h], 15) - Fraction(h4[h], 30))
        for tidx, w_c, nz in sos_nz:
            M = Ms[tidx]
            den = Ms_den[tidx]
            quad = Fraction(0)
            for i, fi in nz:
                for j, fj in nz:
                    val = M[i][j]
                    if val != 0:
                        quad += fi * fj * val
            rhs += w_c * quad / den

        slack = lhs - rhs
        assert slack >= 0, f"NEGATIVE SLACK on 6-vtx graph {gi}: {slack}"
        if slack == 0:
            zero_count += 1
        if min_slack is None or slack < min_slack:
            min_slack = slack

    print("VERIFIED 100% EXACTLY (0 floats, pure Fraction arithmetic):")
    print(f"  alpha = {alpha} = {float(alpha):.6f} (Fan 1988: 1.3125; Butterfly 2026 upper bound: 1.463877)")
    print(f"  6-vertex SOS terms = {len(sos_terms)}, lam0 = {lam0}")
    print(f"  All 156 unlabeled 6-vertex graphs passed with slack >= 0 (min_slack = {min_slack}, exact-zero graphs = {zero_count}).")

if __name__ == "__main__":
    main()
