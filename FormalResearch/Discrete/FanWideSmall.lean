import FormalResearch.Discrete.FanWideCoarse

/-!
# A uniform estimate for small model values

If the model is bounded, the power exponent must be small even
when the integer gap itself is unbounded. Both exponential terms
can then be compared at arbitrarily close relative precision.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {m θ δ K : ℝ}

theorem wide_small (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (s : (Fintype.card V:ℝ) ≤ m+1) (t : 1 ≤ m)
    (v : 0 < θ) (l : θ < 1) (o : δ*log (2/θ) ≤ log (1+θ))
    (k₀ : 1 ≤ K) (i : K ≤ θ*loss k) (r : K ≤ exp (δ*log (θ*loss k)))
    (f : (1+θ)*wideModel m d k < K) :
    starContrast p R d k ≤ (1+θ)^2*wideModel m d k := by
  let z := gapShare d k
  let L := loss k
  let B := θ*m*L
  have y : 0 < L := zero_lt_one.trans_le (loss_ge (hd.trans hk.le))
  have g : 0 < B := by unfold B; positivity
  have b : exp (z*log B) ≤ (1+θ)*wideModel m d k :=
    (min_le_iff.mp (wide_probe hd hk t v)).resolve_left (f.trans_le i).not_ge
  have w : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have x : z ≤ δ := by
    by_contra! h
    have q : K ≤ (1+θ)*wideModel m d k := by
      have u : 0 ≤ log (θ*L) := log_nonneg (k₀.trans i)
      refine (r.trans (exp_le_exp.mpr ?_)).trans b
      exact mul_le_mul h.le (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right v.le t) y.le)) u w
    exact f.not_ge q
  have a : exp (z*log (2/θ)) ≤ 1+θ := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp]
    exact (mul_le_mul_of_nonneg_right x (log_nonneg ((one_le_div v).mpr
      (by linarith)))).trans o
  have z' : 2*m*L = (2/θ)*B := by unfold B; field_simp
  refine (wide_coarse hd hk hp pl e s t).trans ?_
  change exp (z*log (2*m*L)) ≤ _
  rw [z',log_mul (by positivity) g.ne',mul_add,exp_add,pow_two,mul_assoc]
  exact mul_le_mul a b (exp_pos _).le (by positivity)

end FormalResearch.Discrete.Paths.Fan
