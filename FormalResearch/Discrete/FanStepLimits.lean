import FormalResearch.Discrete.FanStepProfile

/-!
# Microscopic and macroscopic readings

The first relative correction in the single-extra-leaf comparison
is logistic. The same coefficient holds for every positive gap
that is little-oh of the square of the alphabet size.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x a : ℝ} {k : ℕ}

theorem gap_sandwich (v : 0 < a) :
    exp (-a) ≤ (1-exp (-a))/a ∧ (1-exp (-a))/a ≤ 1 := by
  rw [le_div_iff₀ v,div_le_iff₀ v]
  have z := mul_le_mul_of_nonneg_left (add_one_le_exp a) (exp_pos (-a)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at z
  constructor <;> linarith only [z,add_one_le_exp (-a)]

theorem model_pos (n : 0 < a) (x : ℝ) (u : 0 < k) : 0 < stepModel a x k := by
  have b : 0 < (k:ℝ)/a^2 := by positivity
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos b))) (by positivity)

variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

theorem gap_microscopic (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (h : ∀ᶠ i in atTop, 2 ≤ D i) (k : ∀ᶠ i in atTop, 0 < K i)
    (u : Tendsto (fun i => (D i:ℝ)/(Fintype.card (V i):ℝ)^2 - log (Fintype.card (V i)))
      atTop (𝓝 x))
    (z : Tendsto (fun i => (K i:ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => (peakRatio (V i) (D i) (D i+K i) - 1) /
      ((K i:ℝ)/(Fintype.card (V i):ℝ)^2)) atTop (𝓝 (1/(exp x+1))) := by
  let N (i) := (Fintype.card (V i):ℝ)
  let a (i) := (K i:ℝ)/(N i)^2
  have t : Tendsto (fun i => exp (-(a i))) atTop (𝓝 1) := by
    have b := (continuous_exp.tendsto _).comp z.neg
    rw [neg_zero,exp_zero] at b
    exact b
  have g : ∀ᶠ i in atTop, 0 < a i := by
    filter_upwards [k] with i v
    unfold a N; positivity
  have b : Tendsto (fun i => (1-exp (-(a i)))/(a i)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
      (g.mono fun _ v => (gap_sandwich v).1) (g.mono fun _ v => (gap_sandwich v).2)
  have f := (profile_relative l h k u).mul (b.div
    ((tendsto_const_nhds (x:=exp x)).add t) (by positivity))
  rw [one_mul] at f
  apply f.congr'
  filter_upwards [k] with i w
  have q := (model_pos (by unfold N; positivity : 0 < N i) x w).ne'
  let A := peakRatio (V i) (D i) (D i+K i) - 1
  change A / stepModel (N i) x (K i) * ((1-exp (-(a i)))/a i / (exp x + exp (-(a i)))) = A/a i
  rw [div_right_comm]
  change A / stepModel (N i) x (K i) * (stepModel (N i) x (K i) / a i) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ q]

theorem adjacent_limit (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (h : ∀ᶠ i in atTop, 2 ≤ D i)
    (u : Tendsto (fun i => (D i:ℝ)/(Fintype.card (V i):ℝ)^2 - log (Fintype.card (V i)))
      atTop (𝓝 x)) :
    Tendsto (fun i => (Fintype.card (V i):ℝ)^2 *
      (peakRatio (V i) (D i) (D i+1) - 1)) atTop (𝓝 (1/(exp x+1))) := by
  have t := (tendsto_const_nhds (x:=((1:ℕ):ℝ))).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)
  exact (gap_microscopic (K:=fun _ => 1) l h (Eventually.of_forall fun _ => one_pos) u t).congr
    (fun i => by simp [mul_comm])

theorem gap_macroscopic (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (h : ∀ᶠ i in atTop, 2 ≤ D i) (k : ∀ᶠ i in atTop, 0 < K i)
    (u : Tendsto (fun i => (D i:ℝ)/(Fintype.card (V i):ℝ)^2 - log (Fintype.card (V i)))
      atTop (𝓝 x))
    (z : Tendsto (fun i => (K i:ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 a)) :
    Tendsto (fun i => peakRatio (V i) (D i) (D i+K i)) atTop
      (𝓝 ((1+exp (-x))/(1+exp (-(x+a))))) := by
  have c := u.add z
  have g : Tendsto (fun i => ((D i+K i:ℕ):ℝ)/(Fintype.card (V i):ℝ)^2 -
        log (Fintype.card (V i))) atTop (𝓝 (x+a)) :=
    c.congr (fun i => by rw [Nat.cast_add]; ring)
  apply ((width_transition l u).1.div (width_transition l g).1 (by positivity)).congr'
  filter_upwards [h,k,step_room_eventually l u] with i y w t
  exact (all_pairs_exact (V i) y (Nat.lt_add_of_pos_right w) t).1.csSup_eq.symm

end FormalResearch.Discrete.Paths.Fan
