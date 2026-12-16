import FormalResearch.Discrete.PackedBeamMirror

/-!
# All consecutive runs of vanishing moments
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K} {B C : K} {a j : ℕ}

omit [CharP K 3] in
theorem beam_wind_mul (u v : K) (k : ℕ) :
    beamWind (u*v) k=beamWind u k*beamWind v k := by
  rw [beamWind,beamWind,beamWind,mul_pow,mul_pow,mul_div_mul_comm]

omit [CharP K 3] in
theorem beam_wind_lo (u : K) (n : u≠0) {k : ℕ} (h : k<9) :
    beamWind u k=(u⁻¹)^(9-k) := by
  rw [beamWind,inv_pow,show u^9=u^k*u^(9-k) by rw [← pow_add,Nat.add_sub_of_le h.le]]
  field_simp

omit [CharP K 3] in
theorem beam_wind_hi (u : K) (n : u≠0) {k : ℕ} (h : 9≤k) :
    beamWind u k=u^(k-9) := by
  rw [beamWind,div_eq_iff (pow_ne_zero _ n),← pow_add,Nat.sub_add_cancel h]

theorem beam_slots (p : BeamCentered x B C) (L : K)
    (u : a<29) (v : j<29/(a+1)) :
    (∑ t ∈ beamEdges, ((x t.2-x t.1)*L-x t.1)^a*
        beamWind (x t.2-x t.1) (beamStart a+j))=0 := by
  have z (t : BeamSlot) (e : t∈beamEdges) : x t.2-x t.1≠0 :=
    sub_ne_zero.mpr fun h => (mem_filter.mp e).2 (p.injective h.symm)
  have q := beam_subtest u v
  let k := beamStart a+j
  change (∑ t ∈ beamEdges, ((x t.2-x t.1)*L-x t.1)^a*
        beamWind (x t.2-x t.1) k)=0
  by_cases h : k<9
  · rw [sum_congr rfl (fun t e => congrArg (((x t.2-x t.1)*L-x t.1)^a*·)
        (beam_wind_lo _ (z t e) h))]
    have d : a=0 ∨ a=2 ∧ k=8 := by
      rw [beamScan,if_pos h,decide_eq_true_eq] at q
      exact q
    rcases d with d|⟨d,e⟩
    · rw [d]
      simp only [pow_zero,one_mul]
      rcases Nat.even_or_odd (9-k) with ⟨m,g⟩|g
      · rw [show 9-k=2*m by omega]
        exact beam_even_negative p _ (by omega)
      exact beam_odd_negative x _ g
    rw [d,e]
    simpa using beam_mixed_negative p L
  rw [sum_congr rfl (fun t e => congrArg (((x t.2-x t.1)*L-x t.1)^a*·)
        (beam_wind_hi _ (z t e) (by omega : 9≤k)))]
  rw [beamScan,if_neg h,Bool.and_eq_true,decide_eq_true_eq] at q
  exact beam_positive p L q.2 (by unfold k;omega)

end FormalResearch.Discrete.Tight.Packed
