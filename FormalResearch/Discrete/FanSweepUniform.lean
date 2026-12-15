import FormalResearch.Discrete.FanSweepProfile

/-!
# One alphabet threshold for every rational multiplier

The threshold is independent of d, k and the names of the letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

theorem sweep_uniform {ε : ℝ} (p : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [Nontrivial V], N ≤ Fintype.card V →
      ∀ d k : ℕ, 2 ≤ d → d < k →
        |(conePeak V d k - 1)/sweepModel (Fintype.card V) d k - 1| < ε := by
  by_contra! h
  choose V f v c D K d k u using h
  let : ∀ i, Fintype (V i) := f
  let : ∀ i, Nontrivial (V i) := v
  have t : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => by exact_mod_cast c i) tendsto_natCast_atTop_atTop
  have j := sweep_profile (V:=V) (D:=D) (K:=K) t
    (Eventually.of_forall fun i => ⟨d i,k i⟩)
  obtain ⟨i,a⟩ := ((Metric.tendsto_nhds.mp j) ε p).exists
  rw [Real.dist_eq] at a
  exact (u i).not_gt a

end FormalResearch.Discrete.Paths.Fan
