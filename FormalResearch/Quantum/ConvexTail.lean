import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing curvatures on a half-line

An explicit mean-value proof. The two tail bounds are given in scaled
form and can have unrelated constants; no limit at a singular endpoint
and no differentiability at zero are postulated.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set

theorem convex_tail (f g k : ℝ → ℝ) (A B : ℝ)
    (fc : ∀ t : ℝ, 0 < t → ContinuousOn f (Icc 0 t))
    (fg : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (gk : ∀ t : ℝ, 0 < t → HasDerivAt g (k t) t)
    (kn : ∀ t : ℝ, 0 < t → 0 ≤ k t)
    (ub : ∀ t : ℝ, 0 < t → t*f t ≤ A)
    (lb : ∀ t : ℝ, 0 < t → -B ≤ t*f t) :
    0 ≤ f 0 := by
  by_contra! h
  let t := (|B|+1)/(-f 0)
  have ht : 0 < t := div_pos (by linarith [abs_nonneg B]) (neg_pos.mpr h)
  have big : t * (-f 0) = |B|+1 := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
  have gain : f 0 < f t := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [big,lb t ht,le_abs_self B]
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope f g ht (fc t ht)
    (fun s hs => fg s hs.1)
  have gc : 0 < g c := by
    rw [ec,sub_zero]
    exact div_pos (sub_pos.mpr gain) ht
  let R := (|A| + |f c| + 1)/g c
  have rp : 0 < R := div_pos (by linarith [abs_nonneg A,abs_nonneg (f c)]) gc
  have re : R*g c = |A| + |f c| + 1 := div_mul_cancel₀ _ gc.ne'
  let T := c+1+R
  have ct : c < T := by unfold T; linarith
  have tp := hc.1.trans ct
  have tt : 1 < T := by unfold T; linarith [hc.1]
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope f g ct
    ((fc T tp).mono (fun s hs => ⟨hc.1.le.trans hs.1,hs.2⟩))
    (fun s hs => fg s (hc.1.trans hs.1))
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope g k hu.1
    (fun s hs => (gk s (hc.1.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => gk s (hc.1.trans hs.1))
  have gcu : g c ≤ g u := by
    have z := kn v (hc.1.trans hv.1)
    rw [ev] at z
    have w := (le_div_iff₀ (sub_pos.mpr hu.1)).mp z
    linarith
  have lower := mul_le_mul_of_nonneg_right gcu (sub_pos.mpr ct).le
  rw [eu,div_mul_cancel₀ _ (sub_pos.mpr ct).ne'] at lower
  have ex : T-c = R+1 := by unfold T; ring
  rw [ex,mul_comm (g c),add_mul,re] at lower
  have high : |A| < f T := by linarith [neg_le_abs (f c)]
  have over := mul_lt_mul_of_pos_right tt ((abs_nonneg A).trans_lt high)
  linarith only [over,high,le_abs_self A,ub T tp]

end FormalResearch.Quantum.Erasure
