# Certified Lower Bound $h(n) \ge (\frac{1447}{1000} - o(1)) n$ for Erdős Problem #1033

This release package (`v1.1.0`) contains the manuscript, compiled PDF, Lean 4 formalization, exact rational 6-vertex Flag-Algebra SOS certificate, and two independent zero-float Python verifiers for **Erdős Problem #1033** ([erdosproblems.com/1033](https://www.erdosproblems.com/1033), Bollobás–Erdős triangle degree-sum problem).

## Main Result

Let $h(n)$ be the largest integer such that every simple graph $G$ on $n$ vertices with $e(G) > n^2 / 4$ edges contains a triangle $uvw$ with $d(u) + d(v) + d(w) \ge h(n)$.

> **Theorem.** Every simple graph $G$ on $n$ vertices with $e(G) > n^2 / 4$ edges contains a triangle $uvw$ with
> $$d(u) + d(v) + d(w) \;\ge\; \left(\frac{1447}{1000} - o(1)\right) n \;=\; (1.447 - o(1))\, n.$$

### Context & Scope
- Improves Fan's (1988) lower bound $\frac{21}{16} n = 1.3125\,n$ by $+0.1345$, closing **88.8%** of the gap to the June/July 2026 butterfly blow-up upper bound $h(n) \le 1.463877226\,n$ (which refuted the Bollobás–Erdős $2(\sqrt{3}-1) \approx 1.46410$ conjecture; see also Eriksson's Dec 2, 2026 `airr.science` preprint `ARR-2026-4T0M5SNG8C9DWSBK`).
- Completely self-contained and regularity-free: Case 1 (sparse triangles $|T(G)| \le 10^{-9} n^3$) yields $\ge 1.47\,n$ elementarily via Moon–Moser/Goodman + Markov + Mantel; Case 2 (dense triangles) uses a 69-term exact rational 6-vertex Flag-Algebra SOS certificate (`cert_1033_6v.json`) checked with **0 floating-point operations** across all 156 unlabeled 6-vertex graphs.
- Determining the exact optimal constant of $h(n) \in [1.447, 1.463877226]$ remains open.

## Contents

- `paper.tex` / `paper.pdf` — Self-contained manuscript and compiled PDF.
- `lean1033/` (`Erdos1033.lean`, `lakefile.toml`) — Pure Lean 4.37.0-rc1 formalization (262 lines, zero external deps, 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms): certifies all 6 Case 1 / Case 2 reduction theorems (`[propext, Classical.choice, Quot.sound]`) plus **zero-axiom** pure kernel `decide` certification of the 5-vertex `143/100` SOS certificate across all 34 unlabeled 5-vertex graphs.
- `cert_1033_6v.json` — 69-term exact rational 6-vertex Flag-Algebra SOS certificate (`1447/1000`).
- `verify_1033_6v.py` — Standalone zero-dependency exact `fractions.Fraction` verifier (all 156/156 graphs, 0 violations).
- `indep_verify_1033_6v.py` — Independent from-scratch `networkx.graph_atlas_g()` verifier with random vertex relabeling (all 156/156 graphs, 0 violations).
- `CITATION.cff` / `.zenodo.json` — Citation and Zenodo deposit metadata (`v1.1.0`).
- `SUBMISSION_DRAFTS.md` — Draft update for `teorth/erdosproblems` and submission text for `erdosproblemaday.com/submit`.

## Reproducing

```bash
tectonic paper.tex
lean lean1033/Erdos1033.lean
python3 verify_1033_6v.py
python3 indep_verify_1033_6v.py
```
