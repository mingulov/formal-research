import FormalResearch.Discrete.StarSelect

/-!
# Two length-independent parameters

First fix the number of phase copies from the strict excess margin.
Next absorb the weighted bad-layout cost into the copy budget.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable {s : ℝ}

theorem dense_multiple (r a : ℕ) (ha : 1 ≤ a) (h : s < d*clockExcess) :
    ∃ q : ℕ, a ∣ q ∧ 2 * r.factorial * (clockFactor^d)^q <
      (tax r/9^q/4)^s * (1/4) := by
  have P := tax_pos r
  have pos := clockFactor_pos
  have high : 1 < speed d s ^ a := one_lt_pow₀ (speed_gt h) (by omega)
  obtain ⟨n,hq⟩ := pow_unbounded_of_one_lt (8 * r.factorial / (tax r/4)^s) high
  let q := a*n
  refine ⟨q,dvd_mul_right _ _,?_⟩
  rw [← pow_mul] at hq
  change _ < speed d s ^ q at hq
  rw [speed,inv_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_pow] at hq
  have e : ((9:ℝ)^q)^s = ((9:ℝ)^s)^q := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [div_right_comm,Real.div_rpow (by positivity) (by positivity),e,
    div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith only [hq]

theorem dense_clock (r : ℕ) (h : s < d*clockExcess) :
    ∃ q : ℕ, 2 * r.factorial * (clockFactor^d)^q <
      (tax r/9^q/4)^s * (1/4) := by
  obtain ⟨q,_,hq⟩ := dense_multiple r 1 le_rfl h
  exact ⟨q,hq⟩

theorem dense_cost (r d q : ℕ) :
    ∃ M : ℕ, 0 < M ∧ 2*r^3 ≤ M ∧
      ∀ (l : ℕ) [NeZero l] (J : Type) [Fintype J] [Nonempty J],
      M*l ≤ Fintype.card J →
      (uniform (Spot l r → J)).av (weightBad J (charge r)) ≤
        (clockFactor^d)^q / ((9:ℝ)^(r-1))^q := by
  have pos := clockFactor_pos
  obtain ⟨M,hm,hM⟩ := linear_tail r (charge_one r)
    (show 0 < (clockFactor^d)^q / ((9:ℝ)^(r-1))^q by positivity)
  exact ⟨M+2*r^3,by omega,by omega,fun l _ J _ _ size =>
    hM l J ((Nat.mul_le_mul_right l (show M ≤ M+2*r^3 by omega)).trans size)⟩

theorem dense_margin (hr : 3 ≤ r) (hl : 2 ≤ l)
    {I : ℕ} (size : shades r l ≤ I) :
    (1/2:ℝ) ≤ (1-(r:ℝ)*r/I)^(r*l) ∧ 0 < 1-(r:ℝ)*r/I := by
  have hQ := (shades_bounds hr hl).1
  obtain ⟨a,b⟩ := shades_margin hr hl
  have pp : 0 < 1-(r:ℝ)*r/shades r l := lt_of_lt_of_le (by norm_num) a
  have z : 1-(r:ℝ)*r/shades r l ≤ 1-(r:ℝ)*r/I :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast size)) _
  exact ⟨b.trans (pow_le_pow_left₀ pp.le z _),pp.trans_le z⟩

end FormalResearch.Discrete.Tight.Star
