import FormalResearch.Discrete.FanJumpGrid

/-!
# From a free star to the sharp universal price in one step

The statement is directly about simultaneous caps and uniform
tables. It includes every sufficiently large table size.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] [Nonempty V] {d k : ℕ} {y : ℝ}

theorem free_jump_caps (hd : 2 ≤ d) (hk : d < k) (v : FreeJump V d k y) :
    ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
      Paths.density (uniformPair V) R < 1 ∧
      (∀ j, 1 ≤ j → j ≤ d → Atomic (starCopies 1 j) (uniformPair V) R 1) ∧
      ¬ Atomic (starCopies 1 k) (uniformPair V) R y := by
  obtain ⟨R,a,b,u,w⟩ := v
  obtain ⟨_,_,g⟩ := single_price hd a b rfl
  rw [u,inv_one] at g
  refine ⟨R,a,b,?_,?_⟩
  · intro j f z
    exact star_mono (Fan.one_copy (by omega : 0 < d)) (Fan.one_copy (by omega : 0 < j))
      (by rw [copies_active,copies_active]; exact z) a g
  have t := hd.trans hk.le
  rw [contrast_retained hd t a b rfl,u,one_div] at w
  rw [star_exp t a b rfl,logTariff,exp_neg,exp_log (single_price t a b rfl).1]
  exact w.not_ge

theorem jump_saturation (hk : 3 ≤ k) (y : ℝ) :
    y < loss k ↔
      ∃ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], n ≤ Fintype.card V →
        ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
          Paths.density (uniformPair V) R < 1 ∧
          (∀ j, 1 ≤ j → j < k → Atomic (starCopies 1 j) (uniformPair V) R 1) ∧
          ¬ Atomic (starCopies 1 k) (uniformPair V) R y := by
  have hd : 2 ≤ k-1 := by omega
  have f : k-1 < k := by omega
  constructor
  · intro l
    obtain ⟨n,g⟩ := jump_fixed hd f l
    refine ⟨n,fun V _ _ h => ?_⟩
    obtain ⟨R,a,b,z,v⟩ := free_jump_caps hd f (g V h)
    exact ⟨R,a,b,fun j r l => z j r (by omega),v⟩
  rintro ⟨n,g⟩
  obtain ⟨R,a,b,_,v⟩ := g (Fin (n+1)) (by simp)
  have m : 2 ≤ k := by omega
  rw [star_exp m a b rfl,logTariff,exp_neg,exp_log (single_price m a b rfl).1,not_le] at v
  exact v.trans (inv_lt_inv₀ (single_price m a b rfl).1 (retained_spec m).1 |>.mpr
    (all_prices_strict m a b rfl))

theorem fixed_peak_limit {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (hd : 2 ≤ d) (hk : d < k) (n : Tendsto (fun i => Fintype.card (X i)) atTop atTop) :
    Tendsto (fun i => peakRatio (X i) d k) atTop (𝓝 (loss k)) := by
  apply tendsto_order.mpr
  constructor
  · intro y l
    obtain ⟨m,f⟩ := jump_fixed hd hk l
    exact (n.eventually_ge_atTop m).mono fun i g => jump_below_peak (f (X i) g)
  intro y l
  exact Eventually.of_forall fun i => (peak_upper (X i) hd hk.le).2.1.trans_lt l

end FormalResearch.Discrete.Paths.Fan
