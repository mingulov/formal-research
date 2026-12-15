import FormalResearch.Discrete.FanSlicePeak

/-!
# The threshold of the degree cone

Even allowing arbitrary starting and final degrees, the first
feasible pair gives the full critical-window optimum.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x c : ℝ} {N : ℕ → ℝ} {D K E : ℕ → ℕ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]

theorem slice_room_eventually (l : Tendsto N atTop atTop)
    (h : ∀ᶠ i in atTop, 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/(N i)^2 - log (N i)) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, sliceRoom (N i) (E i) := by
  have v := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp l)
  have t : Tendsto (fun i => ((E i-1:ℕ):ℝ)/(N i)^2 - log (N i)) atTop (𝓝 x) := by
    have f := u.sub v
    rw [sub_zero] at f
    apply f.congr'
    filter_upwards [h] with i a
    rw [Nat.cast_sub (by omega : 1 ≤ E i),Nat.cast_one,Function.comp_apply]
    ring
  have b := (width_power_limit l t).div_atTop l
  have g := (b.const_mul 2).mul ((tendsto_const_nhds (x:=(1:ℝ))).add (tail_load_limit l u))
  rw [mul_zero,zero_mul] at g
  filter_upwards [l.eventually_gt_atTop 0,step_room_eventually l u,g.eventually_lt_const
      (show (0:ℝ) < 1 from one_pos)] with i p a w
  rw [mul_div_cancel_left₀ _ p.ne'] at w
  exact ⟨a,w⟩

theorem slice_critical (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/(Fintype.card (V i):ℝ)^2 - log (Fintype.card (V i)))
      atTop (𝓝 x)) :
    Tendsto (fun i => (Fintype.card (V i):ℝ)^2 *
      (conePeak (V i) (D i) (K i) - 1)) atTop (𝓝 (1/(exp x+1))) ∧
    ∀ᶠ i in atTop, ∀ (R : (Fin 2 → V i) → Prop) (s j : ℕ), 2 ≤ s → s < j →
      D i*j ≤ K i*s → 0 < Paths.density (uniformPair (V i)) R →
      Paths.density (uniformPair (V i)) R < 1 →
      (starContrast (uniformPair (V i)) R s j = conePeak (V i) (D i) (K i) ↔
        s=E i ∧ j=E i+1 ∧ widthRows R) := by
  have h := t.mono (fun _ v => v.2.2.2)
  have r := slice_room_eventually l h u
  constructor
  · apply (adjacent_limit l h u).congr'
    filter_upwards [t,r] with i w a
    have e := (slice_peak (V i) w.1 w.2.1 w.2.2.1 w.2.2.2 a).1
    have n : 2 ≤ (Fintype.card (V i):ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V i))
    rw [e,step_gain_identity n a.1,peakRatio,
      (all_pairs_exact (V i) w.2.2.2 (Nat.lt_succ_self _) a.1).1.csSup_eq]
  filter_upwards [t,r] with i w a
  exact (slice_peak (V i) w.1 w.2.1 w.2.2.1 w.2.2.2 a).2

end FormalResearch.Discrete.Paths.Fan
