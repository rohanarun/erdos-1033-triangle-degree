# Submission Drafts (Erdős Problem #1033 — v1.1.0)

---

## 1. Draft PR / Comment for `teorth/erdosproblems` (#1033)

**Title:** `Problem #1033: Certified lower bound h(n) >= (1447/1000 - o(1))n via exact rational 6-vertex Flag-Algebra SOS`

**Body:**
> We prove an unconditional, regularity-free lower bound for Erdős Problem #1033:
> $$h(n) \ge \left(\frac{1447}{1000} - o(1)\right) n = (1.447 - o(1))\,n,$$
> improving Fan's (1988) $\frac{21}{16} = 1.3125$ bound by $+0.1345$ and closing **88.8%** of the gap to the June/July 2026 butterfly blow-up upper bound $1.463877226\,n$ (see also Eriksson's Dec 2, 2026 `airr.science` preprint `ARR-2026-4T0M5SNG8C9DWSBK`).
>
> The proof combines an elementary sparse-triangle stability argument ($\ge 1.47\,n$ via Moon–Moser/Goodman + Markov + Mantel) with a 69-term exact rational 6-vertex Flag-Algebra SOS certificate (`cert_1033_6v.json`) checked in pure `fractions.Fraction` arithmetic (0 floats) across all 156 unlabeled 6-vertex simple graphs.
>
> - Preprint (`paper.pdf`), zero-`sorry` Lean 4 formalization (`lean1033/Erdos1033.lean` — 8 theorems including zero-axiom kernel `decide` for the 5-vertex `143/100` certificate), exact rational 6-vertex `1447/1000` certificate (`cert_1033_6v.json`), and two independent zero-float Python verifiers: https://github.com/rohanarun/erdos-1033-triangle-degree

---

## 2. Draft Submission for `erdosproblemaday.com/submit`

- **Problem Number:** 1033
- **Submission Type:** Partial Progress / Certified Quantitative Lower Bound
- **Summary:**
  We prove an unconditional, regularity-free lower bound $h(n) \ge (\frac{1447}{1000} - o(1))n = (1.447 - o(1))n$ for Erdős Problem #1033, improving Fan's (1988) $21/16 = 1.3125$ bound by $+0.1345$ and closing 88.8% of the gap to the June/July 2026 butterfly blow-up upper bound $1.463877226n$ (see also Eriksson's Dec 2, 2026 `airr.science` preprint). The proof combines an elementary sparse-triangle stability argument ($\ge 1.47n$) with a 69-term exact rational 6-vertex Flag-Algebra SOS certificate verified with zero floating-point operations across all 156 unlabeled 6-vertex simple graphs.
- **Links:** https://github.com/rohanarun/erdos-1033-triangle-degree (includes `paper.pdf`, `cert_1033_6v.json`, and independent zero-float Python verifiers).
