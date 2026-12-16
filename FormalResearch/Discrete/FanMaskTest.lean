import FormalResearch.Discrete.FanMaskExp

/-!
# Removing the auxiliary alphabet

Take limits only in a numerical bound valid for finite target
relations at exactly density p. The sampler laws need not converge.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem mask_average (hp : 0 < P) (pl : P < 1)
    (v : V) (q : V → Law Bool) (bound : ∀ a, ((q a).p true)^d ≤ exp (-f a))
    (U : Finset I) (m : ℕ) [NeZero m] :
    let L := totalLoss U.card d P
    exp L * (iid I (tagLaw m w)).av (fun x =>
      min ((P^U.card)^d) (volume (maskPrior m w v q) maskPair U x ^ d)) ≤
      trialValue U.card L w f + (U.card:ℝ)^2*shortfall m := by
  intro L
  let T := iid I (tagLaw m w)
  let Z (x : I → CardTag V m) := ∑ i ∈ U, f (readTag (x i))
  have g : exp L * (P^U.card)^d ≤ 1 := by rw [mul_comm]; exact (cost_exp _ _ hp pl.le).2
  refine le_trans ?_ (add_le_add_right (tag_repeat_cost m w U) _)
  rw [← tag_trial m w U f L,Law.mass,← Law.av_add,← Law.av_scale]
  apply Law.av_le
  intro x
  have t := mul_le_mul_of_nonneg_left
    (min_le_left ((P^U.card)^d) (volume (maskPrior m w v q) maskPair U x ^ d))
    (exp_pos L).le
  by_cases n : tagRepeat U x
  · rw [if_pos n]
    exact (t.trans g).trans (le_add_of_nonneg_left (payoff_nn _ _))
  rw [if_neg n,add_zero]
  refine le_min (t.trans g) ?_
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (mask_exponential v q bound U x n)) (exp_pos _).le

theorem finite_mask_test {A : Pattern 2 I E} {C : ℝ} (h : AtDensity A P C)
    (r : Repeats A U J) (ne : J.Nonempty) (hp : 0 < P) (pl : P < 1)
    (v : V) (q : V → Law Bool) (e : w.av (fun a => (q a).p true) = P)
    (bound : ∀ a, ((q a).p true)^J.card ≤ exp (-f a)) (m : ℕ) [NeZero m] :
    let L := totalLoss U.card J.card P
    exp L * (P^U.card * (P^U.card)^J.card) ≤
      C * (trialValue U.card L w f + (U.card:ℝ)^2*shortfall m) := by
  intro L
  have g := (mask_density m w v q).trans e
  have a := mixed_test r ne (h _ _ g)
  rw [g] at a
  refine (mul_le_mul_of_nonneg_left a (exp_pos L).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mask_average hp pl v q bound U m)
    (zero_le_one.trans (at_least_one h hp pl.le))

theorem mask_test {A : Pattern 2 I E} {C : ℝ} (h : AtDensity A P C)
    (r : Repeats A U J) (ne : J.Nonempty) (hp : 0 < P) (pl : P < 1)
    (v : V) (q : V → Law Bool) (e : w.av (fun a => (q a).p true) = P)
    (bound : ∀ a, ((q a).p true)^J.card ≤ exp (-f a)) :
    let L := totalLoss U.card J.card P
    exp L * (P^U.card * (P^U.card)^J.card) ≤ C * trialValue U.card L w f := by
  intro L
  have a : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b : Tendsto shortfall atTop (𝓝 0) := by
    have e := (a.const_mul_atTop (by norm_num : (0:ℝ) < 2)).inv_tendsto_atTop
    change Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 0)
    simp only [one_div]
    exact e
  have t := ((b.const_mul ((U.card:ℝ)^2)).const_add (trialValue U.card L w f)).const_mul C
  simp only [mul_zero,add_zero] at t
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop 1] with m hm
  let : NeZero m := ⟨by omega⟩
  exact finite_mask_test h r ne hp pl v q e bound m

end FormalResearch.Discrete.Paths.Fan
