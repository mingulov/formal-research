import FormalResearch.Discrete.FanStepPower

/-!
# The complete high-degree response profile

Use the excess over one as the observation. The error is relative,
uniform over every positive gap including a single extra leaf.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x n : ℝ} {d k : ℕ}

def peakRatio (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) :=
  sSup (pairResponses V d k)

def tailLoad (n : ℝ) (d : ℕ) := (n-1)*widthQ n^d

def stepModel (n x : ℝ) (k : ℕ) :=
  (1-exp (-(k/n^2)))/(exp x + exp (-(k/n^2)))

theorem peak_excess (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : 0 < k) (v : stepRoom (Fintype.card V) d) :
    let n := (Fintype.card V:ℝ)
    peakRatio V d (d+k) - 1 = (1-widthQ n^k)/((tailLoad n d)⁻¹ + widthQ n^k) := by
  intro n
  have t : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have g : 0 < n-1 := by linarith
  have q := (width_log t).1
  have z : 0 < tailLoad n d := mul_pos g (pow_pos q _)
  rw [peakRatio,(all_pairs_exact V hd (Nat.lt_add_of_pos_right hk) v).1.csSup_eq,
    step_unclipped t v,step_unclipped t (step_room_mono t v (Nat.le_add_right _ _)),
    pow_add,← mul_assoc (n-1)]
  change (1+tailLoad n d)/(1+tailLoad n d*widthQ n^k)-1 = _
  field_simp
  ring

theorem profile_finite (V : Type) [Fintype V] [Nontrivial V] (x : ℝ)
    (hd : 2 ≤ d) (hk : 0 < k) (v : stepRoom (Fintype.card V) d) :
    let n := (Fintype.card V:ℝ)
    let A := tailLoad n d
    let ratio := (peakRatio V d (d+k) - 1) / stepModel n x k
    min 1 (A*exp x) ≤ ratio ∧ ratio ≤ (1+2/n)*(1+|A*exp x-1|+A*(2/n)) := by
  intro n A ratio
  have t : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have g : 0 < A := mul_pos (by linarith : 0 < n-1) (pow_pos (width_log t).1 _)
  obtain ⟨a,b,c,u,w⟩ := step_power_compare t hk
  unfold ratio stepModel
  rw [peak_excess V hd hk v]
  exact relative_fractions g (exp_pos x) a b c u w (by unfold n; positivity)

theorem tail_load_limit {N : ℕ → ℝ} {D : ℕ → ℕ}
    (l : Tendsto N atTop atTop)
    (u : Tendsto (fun n => (D n:ℝ)/(N n)^2 - log (N n)) atTop (𝓝 x)) :
    Tendsto (fun n => tailLoad (N n) (D n)) atTop (𝓝 (exp (-x))) := by
  have t := width_power_limit l u
  have g := t.sub (t.div_atTop l)
  rw [sub_zero] at g
  apply g.congr'
  filter_upwards [l.eventually_gt_atTop 0] with n v
  rw [mul_div_cancel_left₀ _ v.ne',tailLoad,sub_mul,one_mul]

theorem profile_relative {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    {D K : ℕ → ℕ} (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (h : ∀ᶠ i in atTop, 2 ≤ D i) (k : ∀ᶠ i in atTop, 0 < K i)
    (u : Tendsto (fun i => (D i:ℝ)/(Fintype.card (V i):ℝ)^2 - log (Fintype.card (V i)))
      atTop (𝓝 x)) :
    Tendsto (fun i => (peakRatio (V i) (D i) (D i+K i) - 1) /
      stepModel (Fintype.card (V i)) x (K i)) atTop (𝓝 1) := by
  have a := tail_load_limit l u
  have b := a.mul_const (exp x)
  rw [← exp_add,neg_add_cancel,exp_zero] at b
  have g := (tendsto_const_nhds (x:=(1:ℝ))).min b
  rw [min_self] at g
  have f := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop l
  have w := (tendsto_const_nhds (x:=(1:ℝ))).add f
  have z := w.mul (((tendsto_const_nhds (x:=(1:ℝ))).add (b.sub_const 1).abs).add (a.mul f))
  simp only [add_zero,sub_self,abs_zero,mul_zero,mul_one] at z
  have t := step_room_eventually l u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g z
  · filter_upwards [h,k,t] with i d₀ k₀ t₀
    exact (profile_finite (V i) x d₀ k₀ t₀).1
  filter_upwards [h,k,t] with i d₀ k₀ t₀
  exact (profile_finite (V i) x d₀ k₀ t₀).2

end FormalResearch.Discrete.Paths.Fan
