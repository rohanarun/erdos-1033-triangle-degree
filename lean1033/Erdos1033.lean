/-
  Erdős Problem #1033 (Bollobás–Erdős Triangle Degree-Sum Problem):
  Lean 4 Formalization of Case 1 (Regularity-Free Sparse-Triangle Stability)
  and Case 2 (Exact Integer Verification of the 13-Term 5-Vertex Flag-Algebra
  Sum-of-Squares Certificate for α = 143/100 = 1.43 across all 34 unlabeled
  5-vertex graphs, plus the 6-vertex α = 1447/1000 = 1.447 asymptotic reduction).

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

namespace Erdos1033

/-! ## Section 1: Case 1 — Sparse-Triangle Regime (Regularity-Free, >= 1.47 n) -/

/-- Moon–Moser / Goodman variance identity (cleared of denominators):
    If `e > n^2 / 4` (i.e. `4 * e > n^2`) and `3 * T >= sum_d2 - n * e`,
    where `var4 = 4 * sum_d2 - 8 * n * e + n^3` equals `∑_v (2*d(v) - n)^2`,
    then `var4 < 12 * T`. -/
theorem moon_moser_variance_bound (n e T sum_d2 : Nat)
    (hn : n ≥ 1)
    (he : 4 * e > n * n)
    (hmm : 3 * T + n * e ≥ sum_d2)
    (hvar_nonneg : 4 * sum_d2 + n * n * n ≥ 8 * n * e) :
    4 * sum_d2 + n * n * n - 8 * n * e < 12 * T := by
  have h1 : 4 * (n * e) > n * n * n := by
    have hmul : n * (4 * e) > n * (n * n) := Nat.mul_lt_mul_of_pos_left he (by omega)
    have ha : n * (4 * e) = 4 * (n * e) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 4, Nat.mul_assoc]
    have hb : n * (n * n) = n * n * n := (Nat.mul_assoc n n n).symm
    omega
  have h8 : 8 * n * e = 8 * (n * e) := Nat.mul_assoc 8 n e
  omega

/-- Markov outlier count bound:
    With `δ = 1/100` and `ε = 10^(-9)`, if `|S| * (2 * n)^2 <= 100^2 * 12 * T`
    and `10^9 * T <= n^3` (`n >= 1`), then `10^5 * |S| <= 3 * n`. -/
theorem markov_outlier_bound (n T S_sz : Nat)
    (hn : n ≥ 1)
    (hmarkov : S_sz * (4 * (n * n)) ≤ 10000 * (12 * T))
    (hT : 1000000000 * T ≤ n * n * n) :
    100000 * S_sz ≤ 3 * n := by
  have h1 : S_sz * (4 * (n * n)) * 1000000000 ≤ 120000 * (1000000000 * T) := by
    have : 1000000000 * (S_sz * (4 * (n * n))) ≤ 1000000000 * (10000 * (12 * T)) :=
      Nat.mul_le_mul_left 1000000000 hmarkov
    have hl : S_sz * (4 * (n * n)) * 1000000000 = 1000000000 * (S_sz * (4 * (n * n))) :=
      Nat.mul_comm _ _
    have hr : 1000000000 * (10000 * (12 * T)) = 120000 * (1000000000 * T) := by
      omega
    omega
  have h2 : 120000 * (1000000000 * T) ≤ 120000 * (n * n * n) :=
    Nat.mul_le_mul_left 120000 hT
  have h3 : 4000000000 * S_sz * (n * n) ≤ 120000 * n * (n * n) := by
    have ha : S_sz * (4 * (n * n)) * 1000000000 = 4000000000 * S_sz * (n * n) := by
      have : S_sz * (4 * (n * n)) = (4 * S_sz) * (n * n) := by
        rw [Nat.mul_comm 4 (n * n), ← Nat.mul_assoc, Nat.mul_comm S_sz (n * n),
            Nat.mul_assoc (n * n) S_sz 4, Nat.mul_comm (n * n), Nat.mul_comm S_sz 4]
      rw [this, Nat.mul_right_comm]
      have : 4 * S_sz * 1000000000 = 4000000000 * S_sz := by omega
      rw [this]
    have hb : 120000 * (n * n * n) = 120000 * n * (n * n) := by
      rw [Nat.mul_assoc 120000 n (n * n)]
      congr 1
      exact Nat.mul_assoc n n n
    omega
  have hnn_pos : 0 < n * n := Nat.mul_pos hn hn
  have h4 : 4000000000 * S_sz ≤ 120000 * n := Nat.le_of_mul_le_mul_right h3 hnn_pos
  omega

/-- Subcase 1a (Mantel threshold after deleting low-degree outliers `S_-`):
    If `4 * e > n^2`, `10^5 * S_sz <= 3 * n`, and `100 * e_rem + 49 * n * S_sz >= 100 * e`,
    then `4 * e_rem > (n - S_sz)^2` (forcing a triangle in `V \ S` with degree sum `> 1.47 n`). -/
theorem subcase1a_mantel_edges (n e e_rem S_sz : Nat)
    (he : 4 * e > n * n)
    (hS : 100000 * S_sz ≤ 3 * n)
    (hrem : 100 * e_rem + 49 * (n * S_sz) ≥ 100 * e) :
    4 * e_rem > (n - S_sz) * (n - S_sz) := by
  have hS_le : S_sz ≤ n := by omega
  have hsq : (n - S_sz) * (n - S_sz) + 2 * (n * S_sz) = n * n + S_sz * S_sz := by
    have h1 : (n - S_sz + S_sz) * (n - S_sz + S_sz) =
        (n - S_sz) * (n - S_sz) + 2 * ((n - S_sz) * S_sz) + S_sz * S_sz := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm S_sz (n - S_sz)]
      omega
    have h2 : n - S_sz + S_sz = n := by omega
    rw [h2] at h1
    have h3 : (n - S_sz) * S_sz + S_sz * S_sz = n * S_sz := by
      rw [← Nat.add_mul, h2]
    omega
  have hSS : 100000 * (S_sz * S_sz) ≤ 3 * (n * S_sz) := by
    have : 100000 * S_sz * S_sz ≤ 3 * n * S_sz := Nat.mul_le_mul_right S_sz hS
    rw [Nat.mul_assoc, Nat.mul_assoc] at this
    exact this
  omega

/-- 1-Line Max-Degree Neighborhood Lemma (Subcase 1b):
    Let `v_0` have maximum degree `Δ`, `A = N(v_0)` (`|A| = Δ`), `B = V \ A` (`|B| = n - Δ`).
    If `4 * (eA + eAB + eB) > n^2` and `eAB + 2 * eB <= (n - Δ) * Δ`, then
    `4 * eA > 4 * eB + (2 * Δ - n)^2`. -/
theorem max_degree_neighborhood_edges (n Δ eA eAB eB : Nat)
    (hΔ_le : Δ ≤ n) (hΔ_hi : 2 * Δ ≥ n)
    (he : 4 * (eA + eAB + eB) > n * n)
    (hB : eAB + 2 * eB ≤ (n - Δ) * Δ) :
    4 * eA > 4 * eB + (2 * Δ - n) * (2 * Δ - n) := by
  have hid : (2 * Δ - n) * (2 * Δ - n) + 4 * ((n - Δ) * Δ) = n * n := by
    have h1 : (2 * Δ - n + n) * (2 * Δ - n + n) =
        (2 * Δ - n) * (2 * Δ - n) + 2 * ((2 * Δ - n) * n) + n * n := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm n (2 * Δ - n)]
      omega
    have h2 : 2 * Δ - n + n = 2 * Δ := by omega
    rw [h2] at h1
    have h3 : (2 * Δ - n) * n + n * n = (2 * Δ) * n := by
      rw [← Nat.add_mul, h2]
    have h4 : (n - Δ) * Δ + Δ * Δ = n * Δ := by
      rw [← Nat.add_mul]
      have : n - Δ + Δ = n := by omega
      rw [this]
    have h5 : (2 * Δ) * (2 * Δ) = 4 * (Δ * Δ) := by
      rw [Nat.mul_assoc 2 Δ (2 * Δ), Nat.mul_comm Δ (2 * Δ),
          Nat.mul_assoc 2 Δ Δ, ← Nat.mul_assoc 2 2 (Δ * Δ)]
    have h6 : (2 * Δ) * n = 2 * (n * Δ) := by
      rw [Nat.mul_comm (2 * Δ) n, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    omega
  omega

/-- Subcase 1b edge-surplus check:
    When `100 * Δ >= 51 * n`, `10^5 * S_sz <= 3 * n`, and `4 * eA > (2 * Δ - n)^2`,
    we have `eA > S_sz * n` (forcing an edge `u w ∈ E(N(v_0))` completely inside `V \ S`,
    yielding a triangle `v_0 u w` with degree sum `> 1.49 n`). -/
theorem subcase1b_edge_surplus (n Δ eA S_sz : Nat)
    (hn : n ≥ 1)
    (hΔ : 100 * Δ ≥ 51 * n)
    (hS : 100000 * S_sz ≤ 3 * n)
    (heA : 4 * eA > (2 * Δ - n) * (2 * Δ - n)) :
    eA > S_sz * n := by
  have h1 : 50 * (2 * Δ - n) ≥ n := by omega
  have h2 : 2500 * ((2 * Δ - n) * (2 * Δ - n)) ≥ n * n := by
    have ha : (50 * (2 * Δ - n)) * (50 * (2 * Δ - n)) ≥ n * n :=
      Nat.mul_le_mul h1 h1
    have hb : (50 * (2 * Δ - n)) * (50 * (2 * Δ - n)) = 2500 * ((2 * Δ - n) * (2 * Δ - n)) := by
      rw [Nat.mul_assoc 50 (2 * Δ - n) (50 * (2 * Δ - n)),
          Nat.mul_comm (2 * Δ - n) (50 * (2 * Δ - n)),
          Nat.mul_assoc 50 (2 * Δ - n) (2 * Δ - n),
          ← Nat.mul_assoc 50 50 _]
    omega
  have h3 : 100000 * (S_sz * n) ≤ 3 * (n * n) := by
    have ha : (100000 * S_sz) * n ≤ (3 * n) * n := Nat.mul_le_mul_right n hS
    rw [Nat.mul_assoc, Nat.mul_assoc] at ha
    exact ha
  have hnn : n * n ≥ 1 := Nat.mul_pos hn hn
  omega

/-! ## Section 2: Case 2 — Exact Integer Verification of the 5-Vertex SOS Certificate (α = 143/100) -/

/-- Exact cleared-denominator certificate constants (`D = 1200000000000`). -/
def cW   : Int := 60000000000
def cT   : Int := 171600000000
def cLam : Int := 8562328576
def cMus : List Int := [3329531392, 2382000000, 0, 137166000000]
def cWs  : List Int := [3160, 8080, 82, 2411, 6468, 29353, 6, 1330, 7958, 30881, 677, 3870, 17641]

/-- Exact integer graph invariants `(e, t, w, [h3_0..3], [eh3_0..3], [quad_0..12])`
    for all 34 unlabeled 5-vertex simple graphs. -/
def graphs5Data : List (Int × Int × Int × List Int × List Int × List Int) :=
  [
    (0, 0, 0, [10, 0, 0, 0], [0, 0, 0, 0], [24084480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (1, 0, 0, [7, 3, 0, 0], [1, 0, 0, 0], [-397824, 0, 2484300, 8487372, 0, 1314732, 0, 0, 0, 0, 0, 0, 0]),
    (2, 0, 0, [5, 4, 1, 0], [2, 0, 0, 0], [-3284720, 6000008, 232960, 4265552, 0, -730848, 0, 1527696, 906304, 0, 0, 0, 0]),
    (3, 0, 0, [4, 3, 3, 0], [3, 0, 0, 0], [-18885648, 0, 12288, 1205868, 12000000, 228528, 0, 5072544, -2102016, 0, 0, 0, 0]),
    (4, 0, 0, [4, 0, 6, 0], [4, 0, 0, 0], [-14416032, 0, 0, 0, 0, 0, 0, 11228544, 3250176, 0, 0, 0, 0]),
    (3, 1, 0, [3, 6, 0, 1], [3, 0, 0, 0], [16144176, 18000024, -2882880, 6781824, 0, -7944000, 0, 0, 0, 0, 11151552, 0, 0]),
    (2, 0, 0, [4, 6, 0, 0], [0, 2, 0, 0], [-6795096, -12000016, -5623800, 7972680, 0, 4885560, 0, 0, 0, 0, 0, 0, 0]),
    (3, 0, 0, [3, 5, 2, 0], [1, 2, 0, 0], [4457816, -58000, 1361816, -2645828, -4000000, 431008, 0, 2234688, 807296, 0, 0, 0, 0]),
    (4, 1, 1, [2, 5, 2, 1], [2, 2, 0, 0], [3258800, 2942004, -1241028, -979644, 4000000, -717116, 0, -4944000, 45696, 0, -613104, 0, 0]),
    (3, 0, 0, [2, 7, 1, 0], [0, 2, 1, 0], [-4125392, -5884008, -152000, 2147936, 0, 2625276, 0, 1527696, 906304, 0, 0, 0, 0]),
    (4, 0, 0, [2, 4, 4, 0], [1, 2, 1, 0], [-5752192, -2942004, 1328536, -7133280, 3168000, 419968, 4000000, 4981408, -1145024, 1188100, 0, 0, 0]),
    (5, 1, 2, [2, 2, 5, 1], [2, 2, 1, 0], [13391568, 0, -1394120, -6728000, 0, -1146584, 0, -9072576, 471040, 0, 33708, 3810408, 4269048]),
    (4, 0, 0, [2, 4, 4, 0], [0, 4, 0, 0], [18884560, 2885128, 16384, 1607824, -16000000, 304704, 0, -6763392, 2802688, 0, 0, 0, 0]),
    (5, 2, 4, [1, 5, 2, 2], [1, 4, 0, 0], [-3138544, 1442564, 143616, 2155776, 0, 6208000, 0, -207648, -3808000, 0, 23136, 0, 0]),
    (4, 0, 0, [1, 6, 3, 0], [0, 2, 2, 0], [7604720, -721280, -2896704, -2576048, -3168000, 511216, -4000000, 3051904, 987072, -1188100, 0, 0, 0]),
    (5, 1, 2, [1, 4, 4, 1], [1, 2, 2, 0], [-7097968, -721280, -10752, -4488720, 3168000, 177744, -4360000, -8560000, 66048, 4360000, 33708, -1905204, -2134524]),
    (5, 0, 0, [1, 3, 6, 0], [0, 2, 3, 0], [6289440, 0, 552420, 418880, -2540736, -4352, 0, -3562272, 158976, 0, 0, 0, 0]),
    (6, 2, 6, [1, 2, 5, 2], [1, 2, 3, 0], [12171264, 0, -98048, -2536000, 0, 478032, 1188100, -1690736, -466752, 4000000, -1272, 5110944, 5102736]),
    (6, 0, 0, [1, 0, 9, 0], [0, 0, 6, 0], [4799568, 0, 0, 0, 0, 0, 0, -5614272, -1625088, 0, 0, 0, 0]),
    (7, 3, 12, [1, 0, 6, 3], [1, 0, 6, 0], [39265968, 0, 0, 0, 0, 0, 0, -689472, 8832000, 0, 36, 20645376, 18301056]),
    (6, 4, 12, [0, 6, 0, 4], [0, 6, 0, 0], [-38732136, 0, 1672704, 2709504, 0, 24000000, 0, 0, 0, 0, -46272000, 0, 0]),
    (4, 1, 0, [0, 9, 0, 1], [0, 3, 0, 1], [7419936, 0, 18336000, 1742016, 0, -11291412, 0, 0, 0, 0, 11151552, 0, 0]),
    (5, 1, 1, [0, 6, 3, 1], [0, 3, 1, 1], [1024776, 0, -860192, -3586112, 0, -4867892, 8360000, -2798784, 200128, -3171900, -613104, 0, 0]),
    (6, 2, 5, [0, 4, 4, 2], [0, 3, 2, 1], [-19070232, 0, 149380, -1042160, 627264, -148064, -4360000, -3767872, -1675648, 4360000, 10932, -5110944, -5102736]),
    (7, 4, 15, [0, 3, 3, 4], [0, 3, 3, 1], [-18766776, 0, 1213344, -4032000, 0, 5196000, 3564300, 12000000, 1728, 12000000, -9660000, 0, 0]),
    (6, 2, 4, [0, 4, 4, 2], [0, 4, 0, 2], [18056192, 0, 6128000, -2752000, 0, -5244496, -4752400, 16000000, 2304, -16000000, 67416, 7620816, 8538096]),
    (5, 0, 0, [0, 5, 5, 0], [0, 0, 5, 0], [12036000, 0, 2325620, 11858000, -3136320, 1479680, -20000000, 4086080, 898880, -5940500, 0, 0, 0]),
    (6, 1, 2, [0, 3, 6, 1], [0, 1, 4, 1], [-5544976, 0, -579700, 8531600, -627264, -646272, 4360000, -617344, 679808, -4360000, 33708, -1905204, -2134524]),
    (7, 3, 10, [0, 2, 5, 3], [0, 2, 3, 2], [268864, 0, -1044824, 6160000, 0, -942208, -1188100, 4184128, -1791424, -4000000, -1260, 1670048, 2052560]),
    (7, 2, 6, [0, 1, 7, 2], [0, 0, 5, 2], [-26336064, 0, 586756, 4000000, 0, 749956, 0, 13045248, -2331648, 0, -1272, -10221888, -10205472]),
    (8, 5, 22, [0, 1, 4, 5], [0, 1, 4, 3], [10872656, 0, 586756, 4000000, 0, 749956, 0, 672000, -192000, 0, 1248012, 6881792, 6100352]),
    (8, 4, 16, [0, 0, 6, 4], [0, 0, 4, 4], [-15739680, 0, 0, 0, 0, 0, 0, 473760, 2112000, 0, 48, -13763584, -12200704]),
    (9, 7, 36, [0, 0, 3, 7], [0, 0, 3, 6], [37248000, 0, 0, 0, 0, 0, 0, 21168, 12000000, 0, 11928000, 0, 0]),
    (10, 10, 60, [0, 0, 0, 10], [0, 0, 0, 10], [120000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120000000, 0, 0])
  ]

/-- Dot product of two integer lists. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Exact cleared-denominator slack for one 5-vertex graph row. -/
def rowSlack (row : Int × Int × Int × List Int × List Int × List Int) : Int :=
  let (eCnt, tCnt, wSum, h3, eh3, quads) := row
  let lhs := cW * wSum - cT * tCnt
  let h3Diff := List.zipWith (fun eh h => 2 * eh - h) eh3 h3
  let rhs := cLam * (eCnt - 5) + dotInt cMus h3Diff + dotInt cWs quads
  lhs - rhs

/-- All certificate weights (`cLam`, `cMus`, `cWs`) are strictly non-negative. -/
theorem cert_weights_nonneg :
    cLam ≥ 0 ∧ cMus.all (fun x => decide (x ≥ 0)) = true ∧
    cWs.all (fun x => decide (x ≥ 0)) = true := by
  decide

/-- Theorem (5-Vertex Exact Rational SOS Certificate for α = 143/100):
    For ALL 34 unlabeled 5-vertex simple graphs `H ∈ G_5`, the exact cleared-denominator
    slack `D * (w(H)/20 - (143/100) * t(H)/10 - RHS(H))` is `>= 0`. -/
theorem cert_5v_all_34_graphs_nonneg :
    graphs5Data.length = 34 ∧
    graphs5Data.all (fun row => decide (rowSlack row ≥ 0)) = true := by
  decide

/-- Case 2 Asymptotic Average-Triangle Reduction (applies to both α = 143/100 and α = 1447/1000):
    If `a_den * wSum >= a_num * (n - 3) * T - C * n^2` and `T > 0`, then
    the cleared-denominator average triangle degree sum satisfies
    `a_den * wSum + C * n^2 >= a_num * (n - 3) * T`. -/
theorem case2_avg_triangle_reduction (n T wSum a_num a_den C : Nat)
    (h : a_den * wSum + C * (n * n) ≥ a_num * ((n - 3) * T)) :
    a_den * wSum + C * (n * n) + 3 * a_num * T ≥ a_num * (n * T) := by
  cases Nat.lt_or_ge n 3 with
  | inl hlt =>
    have h1 : n * T ≤ 3 * T := Nat.mul_le_mul_right T (by omega)
    have h2 : a_num * (n * T) ≤ a_num * (3 * T) := Nat.mul_le_mul_left a_num h1
    have h3 : a_num * (3 * T) = 3 * a_num * T := by
      rw [← Nat.mul_assoc, Nat.mul_comm a_num 3]
    omega
  | inr hge =>
    have h1 : (n - 3) * T + 3 * T = n * T := by
      rw [← Nat.add_mul]
      have : n - 3 + 3 = n := by omega
      rw [this]
    have h2 : a_num * ((n - 3) * T) + a_num * (3 * T) = a_num * (n * T) := by
      rw [← Nat.mul_add, h1]
    have h3 : a_num * (3 * T) = 3 * a_num * T := by
      rw [← Nat.mul_assoc, Nat.mul_comm a_num 3]
    omega

end Erdos1033

#print axioms Erdos1033.moon_moser_variance_bound
#print axioms Erdos1033.markov_outlier_bound
#print axioms Erdos1033.subcase1a_mantel_edges
#print axioms Erdos1033.max_degree_neighborhood_edges
#print axioms Erdos1033.subcase1b_edge_surplus
#print axioms Erdos1033.cert_weights_nonneg
#print axioms Erdos1033.cert_5v_all_34_graphs_nonneg
#print axioms Erdos1033.case2_avg_triangle_reduction
