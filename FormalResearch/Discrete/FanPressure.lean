import FormalResearch.Discrete.FanAtDensity

/-!
# Finite bounds in the density transition

Let Q = log d + s log(1/P). The logarithmic charge gives a
particularly simple estimate for the distance of the cap from one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def chargeAt (s d : ℕ) (P : ℝ) := log (d:ℝ) - s*log P
def priceAt (s d : ℕ) (P : ℝ) := optimumAt (biclique s d) P

variable (hs : 2 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)

include hs hd hp pl in
theorem pressure : 0 < log ((d:ℝ)-1) - s*log P := by
  have a : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hp pl)).trans_le
    (Real.log_nonneg (by linarith)))

include hs hd hp in
theorem gap_log :
    log ((d:ℝ)-1) - s*log P ≤ -((d:ℝ)-1)*log (gapAt s d P) := by
  have a : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨b,e⟩ := gap_spec hs hd hp
  obtain ⟨z,u⟩ := shape_bounds (width_pos hs hd)
  have f := congrArg log e
  rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,Real.log_div
    (by positivity) (sub_pos.mpr a).ne',Real.log_mul z.ne' (by positivity),Real.log_pow] at f
  linarith only [f,Real.log_nonpos z.le u]

include hs hd hp pl in
theorem price_distance : 1 ≤ priceAt s d P ∧
    (priceAt s d P-1) * (log ((d:ℝ)-1)-s*log P) ≤ (d:ℝ)-1 := by
  have g := biclique_cost hs hd hp pl
  refine ⟨(le_max_left _ _).trans g.1,?_⟩
  have b : priceAt s d P ≤ capAt s d P := g.2.trans (min_le_right _ _)
  have pos := pressure hs hd hp pl
  have a : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  let t := gapAt s d P
  have t₀ : 0 < t := (gap_spec hs hd hp).1
  have t₁ : t < 1 := gap_small hs hd hp pl
  have den := sub_pos.mpr t₁
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right b 1) pos.le) ?_
  have eq : capAt s d P - 1 = t/(1-t) := by
    change (1-t)⁻¹ - 1 = _
    field_simp
    ring
  rw [eq,div_mul_eq_mul_div,div_le_iff₀ den]
  have z := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos t₀) t₀.le
  rw [mul_sub,mul_inv_cancel₀ t₀.ne'] at z
  have f := mul_le_mul_of_nonneg_left (gap_log hs hd hp) t₀.le
  change _ ≤ t * (-((d:ℝ)-1)*log t) at f
  linarith only [f,mul_le_mul_of_nonneg_left z (sub_pos.mpr a).le]

include hd in
theorem log_cost : log (d:ℝ) ≤ log ((d:ℝ)-1)+1 := by
  have a : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pd : 0 < (d:ℝ)-1 := by linarith
  have g := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (d:ℝ)) pd)
  rw [Real.log_div (by positivity) pd.ne'] at g
  have v : (d:ℝ)/(d-1) ≤ 2 := (div_le_iff₀ pd).mpr (by linarith)
  linarith

end FormalResearch.Discrete.Paths.Fan
