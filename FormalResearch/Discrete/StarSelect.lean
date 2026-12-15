import FormalResearch.Discrete.StarSheetLaw

/-!
# Selecting a dense witness rather than a small cycle count

Integer Jensen and a density cutoff suffice. The real excess
cost is charged only to sheets above the cutoff.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable {X : Type} [Fintype X] (a : Law X) {v t : X → ℝ} {w s η : ℝ} {n : ℕ}

theorem power_mean_lower (nn : ∀ i, 0 ≤ v i) (pw : 0 < w) (lower : w ≤ a.av v) (n : ℕ) :
    w^n ≤ a.av (fun i => (v i)^n) := by
  let f (i : X) := w^n * (1 + n*(w⁻¹*v i - 1))
  have b (i : X) : f i ≤ (v i)^n := by
    have e : 0 ≤ w⁻¹ * v i := mul_nonneg (by positivity) (nn i)
    have h := one_add_mul_le_pow (a:=w⁻¹*v i - 1) (by linarith) n
    rw [add_sub_cancel, mul_pow,inv_pow] at h
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg pw.le n)).trans_eq (by field_simp)
  refine le_trans ?_ (a.av_le b)
  unfold f
  rw [Law.av_scale,Law.av_add,Law.av_scale,Law.av_sub,
    Law.av_scale,Law.av_const]
  have z : 1 ≤ w⁻¹ * a.av v := by rw [← div_eq_inv_mul]; exact (one_le_div pw).mpr lower
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr z)))

theorem select_sheet (hw : 0 < w) (hn : 1 ≤ n) (hs : 0 ≤ s)
    (margin : 1/2 ≤ η^n) (ep : 0 < η) (vn : ∀ i, 0 ≤ v i) (tn : ∀ i, 0 ≤ t i)
    (edges : η*w ≤ a.av v) (cycles : a.av t < (w/4)^s * (1/4*w^n)) :
    ∃ i, w/4 ≤ v i ∧ t i < (v i) ^ ((n:ℝ)+s) := by
  let u := w/4
  have up : 0 < u := by unfold u; positivity
  by_contra! no
  have bound (i : X) : u^s*((v i)^n - u^n) ≤ t i := by
    rcases le_total u (v i) with h|h
    · have h' := no i h
      rw [Real.rpow_add (up.trans_le h),Real.rpow_natCast,mul_comm] at h'
      exact le_trans (mul_le_mul (Real.rpow_le_rpow up.le h hs)
        (sub_le_self _ (pow_nonneg up.le _)) (sub_nonneg.mpr (pow_le_pow_left₀ up.le h _))
        (Real.rpow_nonneg (up.le.trans h) _)) h'
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ (vn i) h _))).trans (tn i)
  have vbig := power_mean_lower a vn (mul_pos ep hw) edges n
  rw [mul_pow] at vbig
  have usmall : u^n ≤ 1/4*w^n := by
    rw [show u = 1/4*w by unfold u; ring,mul_pow]
    have z := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hn
    rw [pow_one] at z
    exact mul_le_mul_of_nonneg_right z (by positivity)
  have z := (a.av_le bound).trans_lt cycles
  rw [Law.av_scale,Law.av_sub,Law.av_const] at z
  exact (not_lt_of_ge (show 1/4*w^n ≤ a.av (fun i => (v i)^n)-u^n from by
    linarith only [vbig,usmall,mul_le_mul_of_nonneg_right margin (pow_nonneg hw.le n)]))
    (lt_of_mul_lt_mul_left z (by positivity))

end FormalResearch.Discrete.Tight.Star
