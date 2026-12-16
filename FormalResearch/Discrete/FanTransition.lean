import FormalResearch.Discrete.FanNormCost

/-!
# Sharp high-density logarithmic asymptotics

Both dimensions and the density may vary. Unlike an additive
estimate on C log d/d, this controls the ratio in the sparse
complement regime X=d(1−p) tending to infinity.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem scale_transition (s d : ℕ → ℕ) (P : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (hd : ∀ᶠ n in atTop, 2 ≤ d n)
    (hp : ∀ᶠ n in atTop, 0 < P n ∧ P n < 1)
    (near : Tendsto (fun n => (P n)^(s n)) atTop (𝓝 1))
    (large : Tendsto (fun n => scaleLoss (d n) (P n)) atTop atTop)
    (thin : Tendsto (fun n => (s n:ℝ) * log (2*s n:ℝ) /
      log (scaleLoss (d n) (P n))) atTop (𝓝 0)) :
    Tendsto (fun n => normCost (s n) (d n) (P n)) atTop (𝓝 1) := by
  let X (n : ℕ) := scaleLoss (d n) (P n)
  let B (n : ℕ) := P n ^ s n
  have x : Tendsto X atTop atTop := large
  have b : Tendsto B atTop (𝓝 1) := near
  have l : Tendsto (fun n => log (X n)) atTop atTop := tendsto_log_atTop.comp x
  have z : Tendsto (fun n => log (X n)/X n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp x
  have low : Tendsto (fun n => 1/(1+(1-log (B n))/log (X n))) atTop (𝓝 1) := by
    have e := (((b.log one_ne_zero).const_sub 1).div_atTop l).const_add 1
    rw [add_zero] at e
    simpa only [one_div,inv_one] using e.inv₀ one_ne_zero
  rw [Metric.tendsto_nhds]
  intro ε he
  let a := min (ε/4) 1
  have p : 0 < a := by unfold a; positivity
  have h : a ≤ 1 := min_le_right _ _
  have m : a ≤ ε/4 := min_le_left _ _
  have top : Tendsto (fun n => ((1+3*a)*(1+log (X n)/X n)) /
      (B n*(1+log a/log (X n)))) atTop (𝓝 (1+3*a)) := by
    have t := (z.const_add 1).const_mul (1+3*a)
    have v := b.mul ((l.const_div_atTop (log a)).const_add 1)
    have e := t.div v (by norm_num)
    simp only [add_zero,mul_one,div_one] at e
    exact e
  filter_upwards [hs,hd,hp,x.eventually (eventually_gt_atTop 1),
    (x.const_mul_atTop p).eventually (eventually_gt_atTop 1),
    tol_window s X hs x thin p,low.eventually_const_lt (show 1-ε < 1 by linarith),
    top.eventually_lt_const (show 1+3*a < 1+ε by linarith)]
    with n i j g q u t v w
  have left : 1-ε < normCost (s n) (d n) (P n) :=
    v.trans_le (norm_low i j g.1 g.2 q)
  have right : normCost (s n) (d n) (P n) < 1+ε :=
    (norm_high i j g.1 g.2 p h u t).trans_lt w
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [left,right]

theorem fixed_width_transition (hs : 1 ≤ s) (P : ℕ → ℝ)
    (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (near : Tendsto P atTop (𝓝 1))
    (large : Tendsto (fun d : ℕ => (d:ℝ)*(1-P d)) atTop atTop) :
    Tendsto (fun d => priceAt s d (P d) * log ((d:ℝ)*(1-P d)) /
      (d*(1-P d))) atTop (𝓝 1) := by
  have b := near.pow s
  rw [one_pow] at b
  exact scale_transition (fun _ => s) id P (Eventually.of_forall (fun _ => hs))
    (eventually_ge_atTop 2) hp b large
    ((tendsto_log_atTop.comp large).const_div_atTop (s * log (2*s:ℝ)))

end FormalResearch.Discrete.Paths.Fan
