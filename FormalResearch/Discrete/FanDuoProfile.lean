import FormalResearch.Discrete.FanDuoMultiple

/-!
# Exact finite products on heterogeneous star profiles
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {X : Type} [Fintype X] [DecidableEq X] {v r : X → ℕ} {C : ℝ}

theorem profile_tariff (hv : ∀ i, 2 ≤ v i) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (C : ℝ) :
    Atomic (profileStars v) p R C ↔ (∏ i, starMass (v i) p R)⁻¹ ≤ C := by
  rw [forest_tariff (profile_forest v) le_rfl hp pl e,← degree_histogram _ le_rfl]
  have z (i : X) := (single_price (hv i) hp pl e).1
  simp [Fintype.sum_sum_type,profile_active,profile_dummy,degreeTax,hv,Real.exp_sum,
    logTariff,exp_neg,exp_log (z _)]

theorem profile_price (hv : ∀ i, 2 ≤ v i) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    pointPrice (profileStars v) p R = (∏ i, starMass (v i) p R)⁻¹ :=
  pointPrice_eq (profile_tariff hv hp pl e)

theorem profile_boundary (hv : ∀ i, 2 ≤ v i) (q : ℝ) :
    forestBoundary (profileStars v) q = ∏ i, duoCurve (v i) q := by
  simp [forestBoundary,Fintype.prod_sum_type,profile_active,profile_dummy,
    boundaryFactor,duoCurve,hv]

def DuoForest (d : ℕ) (v : X → ℕ) (C : ℝ) :=
  ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
    Fintype.card V ≤ 2 → 0 < Paths.density p R → Paths.density p R < 1 →
    Atomic (starCopies 1 d) p R 1 → Atomic (profileStars v) p R C

def duoForestMass (d : ℕ) (v : X → ℕ) (q : ℝ) := ∏ i, (1-q^d+q^(v i))

omit [DecidableEq X] in
theorem duo_forest_pos (hd : 2 ≤ d) (v : X → ℕ) (n : 0 ≤ q) (l : q ≤ 1) :
    0 < duoForestMass d v q := by
  apply prod_pos
  intro i _
  rcases l.eq_or_lt with g|g
  · simp [g]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (pow_lt_one₀ n g (by omega))) (pow_nonneg n _)

omit [DecidableEq X] in
theorem duo_forest_le (hv : ∀ i, d ≤ v i) (n : 0 ≤ q) (l : q ≤ 1) :
    duoForestMass d v q ≤ 1 := by
  apply prod_le_one
  · exact fun i _ => add_nonneg (sub_nonneg.mpr (pow_le_one₀ n l)) (pow_nonneg n _)
  intro i _
  linarith only [pow_le_pow_of_le_one n l (hv i)]

end FormalResearch.Discrete.Paths.Fan
