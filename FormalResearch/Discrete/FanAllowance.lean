import FormalResearch.Discrete.FanWidth

/-!
# The density-dependent clipping allowance

At a tangent point z, the intercept is (d−1)z^d. Its slope is
chosen to dominate the ratio of the two column weights.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def gapAt (s d : ℕ) (P : ℝ) :=
  (shape (width s d) * P^s / (d-1)) ^ (((d-1:ℕ):ℝ)⁻¹)

def pivotAt (s d : ℕ) (P : ℝ) := (gapAt s d P/(d-1))^((d:ℝ)⁻¹)
def slopeAt (s d : ℕ) (P : ℝ) := d*(pivotAt s d P)^(d-1)
def capAt (s d : ℕ) (P : ℝ) := (1-gapAt s d P)⁻¹

variable (hs : 2 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)

include hs hd hp in
theorem gap_base : 0 < shape (width s d) * P^s / (d-1) := by
  have a := (shape_bounds (width_pos hs hd)).1
  have b : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (by positivity) (sub_pos.mpr b)

include hs hd hp in
theorem gap_spec :
    0 < gapAt s d P ∧ gapAt s d P ^ (d-1) = shape (width s d) * P^s / (d-1) :=
  ⟨Real.rpow_pos_of_pos (gap_base hs hd hp) _,
    Real.rpow_inv_natCast_pow (gap_base hs hd hp).le (by omega)⟩

include hs hd hp pl in
theorem gap_small : gapAt s d P < 1 := by
  have b : (2:ℝ) ≤ d := by exact_mod_cast hd
  have a := (shape_bounds (width_pos hs hd)).2
  have g : P^s < 1 := pow_lt_one₀ hp.le pl (by omega)
  have f : (0:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  apply Real.rpow_lt_one (gap_base hs hd hp).le _ (inv_pos.mpr f)
  rw [div_lt_iff₀ (by linarith : 0 < (d:ℝ)-1),one_mul]
  linarith only [mul_le_of_le_one_left (pow_nonneg hp.le s) a,g,b]

include hs hd hp in
theorem pivot_spec :
    0 < pivotAt s d P ∧ pivotAt s d P ^ d = gapAt s d P/(d-1) := by
  have b : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have a := div_pos (gap_spec hs hd hp).1 (sub_pos.mpr b)
  exact ⟨Real.rpow_pos_of_pos a _,Real.rpow_inv_natCast_pow a.le (by omega)⟩

include hs hd hp in
theorem slope_spec :
    0 < slopeAt s d P ∧ slopeAt s d P ^ d =
      ((d:ℝ)/(d-1))^d * shape (width s d) * P^s := by
  have b : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨a,e⟩ := pivot_spec hs hd hp
  unfold slopeAt
  refine ⟨by positivity,?_⟩
  rw [mul_pow,pow_right_comm,e,div_pow,(gap_spec hs hd hp).2,div_pow]
  have z : ((d:ℝ)-1)^d = ((d:ℝ)-1)^(d-1)*((d:ℝ)-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [z]
  have p := sub_pos.mpr b
  field_simp

include hs hd hp in
theorem tilted_floor (hx : 0 ≤ x) (h : y ≤ slopeAt s d P * x) :
    y - gapAt s d P ≤ min y (x^d) := by
  obtain ⟨a,g⟩ := pivot_spec hs hd hp
  have b : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have t := tangent a.le hx d
  have z : slopeAt s d P * pivotAt s d P = d * (pivotAt s d P)^d := by
    rw [slopeAt,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [← slopeAt,mul_sub,z] at t
  have e := (eq_div_iff (sub_pos.mpr b).ne').mp g
  exact le_min (sub_le_self _ (gap_spec hs hd hp).1.le) (by linarith only [h,t,e])

end FormalResearch.Discrete.Paths.Fan
