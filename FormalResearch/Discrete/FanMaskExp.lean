import FormalResearch.Discrete.FanMaskVolume

/-!
# Passing from arbitrary nonnegative jumps to masks

The jumps may exceed d. Truncate the acceptance probabilities
at zero, then rescale them down to restore exactly the input mean.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem calibrated_mask (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P)
    (n : ∀ i, 0 ≤ f i) (e : s*w.av f = totalLoss s d P) :
    ∃ q : V → Law Bool, w.av (fun a => (q a).p true) = P ∧
      ∀ a, ((q a).p true)^d ≤ exp (-f a) := by
  let r (a : V) := max (1-f a/d) 0
  have t : w.av f = d*(1-P) :=
    mul_left_cancel₀ (show (s:ℝ) ≠ 0 by positivity) e
  have dp : (0:ℝ) < d := by positivity
  have r₀ (a) : 0 ≤ r a := le_max_right _ _
  have r₁ (a) : r a ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (n a) dp.le)) zero_le_one
  have b : P ≤ w.av r := by
    have z := w.av_le (show ∀ a, 1-f a/d ≤ r a from fun a => le_max_left _ _)
    rw [Law.av_sub,Law.av_const,show w.av (fun a => f a/d) = w.av f/d by
      simp only [Law.av,← mul_div_assoc,← sum_div],t,mul_div_cancel_left₀ _ dp.ne'] at z
    linarith only [z]
  let c := P/w.av r
  have cp : 0 < c := div_pos hp (hp.trans_le b)
  have cl : c ≤ 1 := (div_le_one (hp.trans_le b)).mpr b
  let q (a : V) := coin (c*r a) (mul_nonneg cp.le (r₀ a)) (mul_le_one₀ cl (r₀ a) (r₁ a))
  refine ⟨q,?_,?_⟩
  · change w.av (fun a => c*r a) = P
    rw [Law.av_scale]
    exact div_mul_cancel₀ _ (hp.trans_le b).ne'
  intro a
  change (c*r a)^d ≤ _
  rw [show -f a = d*(-(f a/d)) by rw [mul_neg,mul_div_cancel₀ _ dp.ne'],exp_nat_mul]
  apply pow_le_pow_left₀ (mul_nonneg cp.le (r₀ a))
  exact (mul_le_of_le_one_left (r₀ a) cl).trans
    (max_le (by linarith only [add_one_le_exp (-(f a/d))]) (exp_pos _).le)

variable {m : ℕ} [NeZero m]

omit [Fintype I] [DecidableEq I] in
theorem mask_exponential (v : V) (q : V → Law Bool)
    (bound : ∀ a, ((q a).p true)^d ≤ exp (-f a)) (U : Finset I)
    (x : I → CardTag V m) (n : ¬ tagRepeat U x) :
    (volume (maskPrior m w v q) maskPair U x)^d ≤
      exp (-(∑ i ∈ U, f (readTag (x i)))) := by
  rw [mask_volume w v q U x n,← prod_pow,← sum_neg_distrib,exp_sum]
  exact prod_le_prod (fun _ _ => pow_nonneg (Law.nn _ _) _) (fun _ _ => bound _)

end FormalResearch.Discrete.Paths.Fan
