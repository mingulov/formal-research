import FormalResearch.Discrete.FanJumpSquare

/-!
# Finite comparison against the optimal uniform table

A genuine table attains the upper extremum. The lower estimate
uses the exact profile of a single table, not a separate table
at each of the two degrees.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N H S C T d k : ℕ}

theorem peak_attained (V : Type) [Fintype V] [Nontrivial V] (d k : ℕ) :
    IsGreatest (pairResponses V d k) (peakRatio V d k) := by
  have g : (pairResponses V d k).Finite := by
    refine (Set.finite_range (fun R => starContrast (uniformPair V) R d k)).subset ?_
    rintro _ ⟨R,_,_,rfl⟩
    exact ⟨R,rfl⟩
  have h : (pairResponses V d k).Nonempty := by
    have x : 1 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=V)
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨t,u,y,_⟩ := width_pp x
    have c := hole_density v x
    exact ⟨_,oneHole v,(t.trans u).trans_eq c.symm,c.trans_lt y,rfl⟩
  exact ⟨h.csSup_mem g,fun _ a => le_csSup g.bddAbove a⟩

theorem peak_upper (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (hk : d ≤ k) :
    1 ≤ peakRatio V d k ∧ peakRatio V d k ≤ loss k ∧
    peakRatio V d k ^ k ≤ ((Fintype.card V:ℝ) * loss k)^(k-d) := by
  obtain ⟨R,a,b,u⟩ := (peak_attained V d k).1
  obtain ⟨i,j,l⟩ := jump_bound hd hk a b rfl
  rw [← u]
  have z := zero_le_one.trans (loss_ge (hd.trans hk))
  exact ⟨i,j,l.trans (pow_le_pow_left₀ (mul_nonneg
    (le_min (Nat.cast_nonneg _) (inv_nonneg.mpr a.le)) z)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) z) _)⟩

end FormalResearch.Discrete.Paths.Fan
