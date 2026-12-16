import FormalResearch.Discrete.PackedBeamMove

/-!
# Changing variables on every slot
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

def beamTerm (s t : K) (G : K → K → K) (a k : ℕ) (p : Kˣ × K) :=
  G ((p.2+s)/(p.1:K)) ((p.2+t)/(p.1:K))*p.2^a*beamWind (p.1:K) k

theorem beam_push {s t : K} (e : t≠s) (G : K → K → K) (a k : ℕ) :
    ∑ p : Kˣ × K, beamTerm s t G a k p =
      ∑ p : Kˣ × K, (G p.2 (p.2+(p.1:K)⁻¹)*beamWind (p.1:K) k) *
        (((t-s)*((p.1:K)*p.2)-s)^a*beamWind (t-s) k) := by
  let d := Units.mk0 (t-s) (sub_ne_zero.mpr e)
  rw [← (beamMove s d).sum_comp]
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  have y := beam_move s t d rfl u v
  simp only [beamTerm,beamMove,Equiv.coe_fn_mk,Units.val_mul,y.1,y.2,beam_wind_mul]
  change G v (v+(u:K)⁻¹)*((t-s)*((u:K)*v)-s)^a*(beamWind (u:K) k*beamWind (t-s) k)=_
  ring

variable [CharP K 3] {B C : K} {x : Fin 6 → K} {a j : ℕ}

theorem beam_averaged (p : BeamCentered x B C) (G : K → K → K)
    (u : a<29) (v : j<29/(a+1)) :
    (∑ z : Kˣ × K, ∑ t ∈ beamEdges,
      beamTerm (x t.1) (x t.2) G a (beamStart a+j) z)=0 := by
  let k := beamStart a+j
  have e (t : BeamSlot) (w : t∈beamEdges) : x t.2≠x t.1 :=
    fun h => (mem_filter.mp w).2 (p.injective h.symm)
  rw [sum_comm,sum_congr rfl (fun t w => beam_push (e t w) G a k),sum_comm]
  apply sum_eq_zero
  intro z _
  rw [← mul_sum,beam_slots p _ u v,mul_zero]

end FormalResearch.Discrete.Tight.Packed
