import FormalResearch.Discrete.PackedBeamPush

/-!
# Orthogonality to all tests
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {x : Fin 6 → K} {B C : K}

omit [CharP K 3] in
theorem beam_power (q : 30≤Fintype.card K) {a : ℕ} (u : a<29) :
    (∑ v : K, v^a)=0 := by
  by_cases e : a=0
  · rw [e];simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact FiniteField.cast_card_eq_zero K
  obtain ⟨g,h⟩ := orbit_generator K
  have w : (g:K)^a≠1 := by
    intro p
    have f : g^a=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using p)
    have d := Nat.le_of_dvd (by omega : a>0) (orderOf_dvd_iff_pow_eq_one.mpr f)
    omega
  have d : ∑ v : K, ((g:K)*v)^a = ∑ v : K, v^a :=
    Fintype.sum_equiv (Equiv.mulLeft₀ _ g.ne_zero) _ _ (fun _ => rfl)
  simp only [mul_pow,← mul_sum] at d
  exact (mul_eq_zero.mp (show ((g:K)^a-1)*(∑ v : K, v^a)=0 by
    rw [sub_mul,one_mul,d,sub_self])).resolve_left (sub_ne_zero.mpr w)

theorem beam_tests (q : 30≤Fintype.card K) (p : BeamCentered x B C)
    (c : K) (G : K → K → K) : BeamTests (beamPacket x c G) := by
  intro a u j v
  have t := beam_averaged p G u v
  rw [Fintype.sum_prod_type] at t
  simp only [beamPacket,add_mul,Finset.sum_mul,sum_add_distrib]
  have z (y : K) : ∑ r : K, c*r^a*y=0 := by rw [← Finset.sum_mul,← mul_sum,beam_power q u,mul_zero,zero_mul]
  simp only [z,sum_const_zero,zero_add]
  exact t

end FormalResearch.Discrete.Tight.Packed
