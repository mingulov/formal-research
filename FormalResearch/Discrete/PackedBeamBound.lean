import FormalResearch.Discrete.PackedBeamRectangle

/-!
# The two-dimensional support bound
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

theorem beam_budget (w : Kˣ → K → K) {a : ℕ}
    (p : ∀ j<a, ∀ u, beamSlice w j u=0) :
    beamMass (beamSlice w a)*(a+1)≤beamWeight w := by
  let S := univ.filter fun u => beamSlice w a u≠0
  have e : ∑ _u ∈ S, (a+1)=beamMass (beamSlice w a)*(a+1) := by
    rw [sum_const,smul_eq_mul];rfl
  rw [← e]
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ S) (fun _ _ _ => Nat.zero_le _))
  intro u hu
  have y : ∃ v, w u v≠0 := by
    by_contra! z
    exact (mem_filter.mp hu).2 (by simp [beamSlice,z])
  exact beam_strict (x:=fun v : K => v) Function.injective_id (fun j h => p j h u) y

theorem beam_bound (w : Kˣ → K → K) (p : BeamTests w) (v : ∃ u x, w u x≠0) :
    30≤beamWeight w := by
  by_contra! b
  obtain ⟨u,x,n⟩ := v
  have y : beamMass (w u)≤beamWeight w :=
    single_le_sum (f:=fun t => beamMass (w t)) (fun _ _ => Nat.zero_le _) (mem_univ u)
  have m : ∃ a : ℕ, a<29 ∧ ∃ z, beamSlice w a z≠0 := by
    by_contra! r
    have d := beam_strict (x:=fun v : K => v) (w:=w u) (r:=29)
      Function.injective_id (fun j h => r j h u) ⟨x,n⟩
    omega
  obtain ⟨h,e⟩ := Nat.find_spec m
  have j := beam_outer p h e
  have k := beam_budget w (a:=Nat.find m) (by
    intro l t z
    by_contra r
    exact Nat.find_min m t ⟨lt_trans t h,z,r⟩)
  have d := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp j
  exact (not_le.mpr b) (le_trans d k)

end FormalResearch.Discrete.Tight.Packed
