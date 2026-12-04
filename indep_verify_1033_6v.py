#!/usr/bin/env python3
"""
Completely independent adversarial exact-rational verifier for the 6-vertex
Flag-Algebra SOS certificate of Erdős Problem #1033 (cert_1033_6v.json).
Zero floating-point operations. Uses networkx.graph_atlas_g() to independently
obtain all 156 unlabeled 6-vertex graphs (no shared enumeration code!), plus
random vertex relabelings to verify permutation invariance!
"""
import json
import random
import networkx as nx
from fractions import Fraction
from itertools import combinations, permutations

PAIRS4 = list(combinations(range(4), 2))
PAIRS6 = list(combinations(range(6), 2))

def deg_sorted_canon4(adj):
    """Fixed labeled 4-vertex type convention used by cert_1033_6v.json:
    vertices ordered by non-decreasing degree, minimizing edge bitmask."""
    degs = [sum(adj[i]) for i in range(4)]
    best = 64
    for p in permutations(range(4)):
        if any(degs[p[i]] > degs[p[i + 1]] for i in range(3)):
            continue
        m = 0
        for idx, (i, j) in enumerate(PAIRS4):
            if adj[p[i]][p[j]]:
                m |= (1 << idx)
        if m < best:
            best = m
    return best

def main():
    with open("/Users/rohanarun/.gemini/antigravity/scratch/erdos-solver/work/comb/cert_1033_6v.json") as f:
        cert = json.load(f)

    alpha = Fraction(*cert["alpha"])
    lam0 = Fraction(*cert["lam0"])
    mus = [Fraction(*m) for m in cert["mus"]]
    sos_terms = [
        (t["type"], Fraction(*t["weight"]), [Fraction(*x) for x in t["vec"]])
        for t in cert["sos_terms"]
    ]

    assert alpha == Fraction(1447, 1000)
    assert lam0 >= 0
    assert len(mus) == 11 and all(m >= 0 for m in mus)
    assert len(sos_terms) == 69
    for tidx, w, vec in sos_terms:
        assert 0 <= tidx <= 13
        assert w > 0
        exp_dim = 4 if tidx == 0 else (20 if tidx in (1, 2) else 16)
        assert len(vec) == exp_dim

    # Independently obtain all 156 unlabeled 6-vertex graphs from NetworkX Graph Atlas!
    atlas6 = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == 6]
    assert len(atlas6) == 156, f"Expected 156 graphs in atlas, got {len(atlas6)}"

    # Build canonical 4-vertex type table matching cert_1033_6v.json's labeled type convention
    g4_canon_to_id = {}
    mask4_to_id = [0] * 64
    mask4_is_canon = [False] * 64
    for m in range(64):
        a4 = [[0]*4 for _ in range(4)]
        for idx, (i, j) in enumerate(PAIRS4):
            if (m >> idx) & 1:
                a4[i][j] = a4[j][i] = 1
        c = deg_sorted_canon4(a4)
        if c not in g4_canon_to_id:
            g4_canon_to_id[c] = len(g4_canon_to_id)
        mask4_to_id[m] = g4_canon_to_id[c]
        mask4_is_canon[m] = (m == c)
    assert len(g4_canon_to_id) == 11

    pair_to_idx = {}
    c_idx = 0
    for a in range(4):
        for b in range(a, 4):
            pair_to_idx[(a, b)] = c_idx
            c_idx += 1

    Ms_den = [20, 180, 180] + [360] * 11
    sos_nz = [(tidx, w, [(i, v) for i, v in enumerate(vec) if v != 0])
              for tidx, w, vec in sos_terms]

    rng = random.Random(1033)
    min_slack = None
    zero_graphs = []

    for gi, G in enumerate(atlas6):
        # Randomly permute vertex labels to also test permutation invariance!
        perm = list(range(6))
        rng.shuffle(perm)
        adj = [[0]*6 for _ in range(6)]
        for u, v in G.edges():
            pu, pv = perm[u], perm[v]
            adj[pu][pv] = adj[pv][pu] = 1

        e_cnt = G.number_of_edges()
        t_cnt = 0
        w_sum = 0
        M0 = [[0]*4 for _ in range(4)]
        for a, b, c in combinations(range(6), 3):
            ec = adj[a][b] + adj[a][c] + adj[b][c]
            rem = [x for x in range(6) if x not in (a, b, c)]
            ec2 = adj[rem[0]][rem[1]] + adj[rem[0]][rem[2]] + adj[rem[1]][rem[2]]
            M0[ec][ec2] += 1
            if ec == 3:
                t_cnt += 1
                for z in rem:
                    w_sum += adj[a][z] + adj[b][z] + adj[c][z]

        h4 = [0]*11
        eh4 = [0]*11
        M4 = [[[0]*16 for _ in range(16)] for _ in range(11)]
        for sub4 in combinations(range(6), 4):
            m4 = 0
            for idx, (ii, jj) in enumerate(PAIRS4):
                if adj[sub4[ii]][sub4[jj]]:
                    m4 |= (1 << idx)
            hid = mask4_to_id[m4]
            h4[hid] += 1
            u, v = [x for x in range(6) if x not in sub4]
            if adj[u][v]:
                eh4[hid] += 1
            for p4 in permutations(sub4):
                mp = 0
                for idx, (ii, jj) in enumerate(PAIRS4):
                    if adj[p4[ii]][p4[jj]]:
                        mp |= (1 << idx)
                if not mask4_is_canon[mp]:
                    continue
                f1 = adj[p4[0]][u] + 2*adj[p4[1]][u] + 4*adj[p4[2]][u] + 8*adj[p4[3]][u]
                f2 = adj[p4[0]][v] + 2*adj[p4[1]][v] + 4*adj[p4[2]][v] + 8*adj[p4[3]][v]
                M4[hid][f1][f2] += 1
                M4[hid][f2][f1] += 1

        M2e = [[0]*20 for _ in range(20)]
        M2n = [[0]*20 for _ in range(20)]
        for v0 in range(6):
            for v1 in range(6):
                if v0 == v1:
                    continue
                rem = [x for x in range(6) if x != v0 and x != v1]
                tgt = M2e if adj[v0][v1] else M2n
                for u, v in combinations(rem, 2):
                    w, z = [x for x in rem if x != u and x != v]
                    a1 = adj[v0][u] + 2*adj[v1][u]
                    b1 = adj[v0][v] + 2*adj[v1][v]
                    f1 = adj[u][v]*10 + pair_to_idx[(min(a1, b1), max(a1, b1))]
                    a2 = adj[v0][w] + 2*adj[v1][w]
                    b2 = adj[v0][z] + 2*adj[v1][z]
                    f2 = adj[w][z]*10 + pair_to_idx[(min(a2, b2), max(a2, b2))]
                    tgt[f1][f2] += 1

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
        assert slack >= 0, f"NEGATIVE SLACK on atlas6[{gi}] (e={e_cnt}): {slack}"
        if min_slack is None or slack < min_slack:
            min_slack = slack
        if slack == 0:
            zero_graphs.append((e_cnt, tuple(sorted(dict(G.degree()).values()))))

    print("[PASS] Independently verified ALL 156/156 NetworkX Graph-Atlas 6-vertex graphs (randomly relabeled, 0 floats, exact Fraction)!")
    print(f"  alpha = {alpha} = {float(alpha):.6f}")
    print(f"  min_slack = {min_slack}")
    print(f"  exact-zero graphs ({len(zero_graphs)}): {sorted(zero_graphs)}")

if __name__ == "__main__":
    main()
