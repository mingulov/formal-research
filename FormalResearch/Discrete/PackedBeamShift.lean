import FormalResearch.Discrete.PackedBeamTests

/-!
# Sharp lower bound for uncentered packets
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

theorem beam_weight (D : Kˣ → K → K) :
    beamWeight D = Fintype.card {p : Kˣ × K // D p.1 p.2≠0} := by
  have y (P : Kˣ × K → Prop) [DecidablePred P] :
      #{x | P x}=∑ x, if P x then (1:ℕ) else 0 := by rw [sum_boole,Nat.cast_id]
  rw [Fintype.card_subtype,y,Fintype.sum_prod_type]
  simp only [sum_boole,Nat.cast_id,beamWeight,beamMass]

theorem beam_shift (x : Fin 6 → K) (c : K) (G : K → K → K) (w : K) :
    beamWeight (beamPacket (fun i => x i+w) c G) = beamWeight (beamPacket x c G) := by
  apply sum_congr rfl
  intro u _
  have y (P : K → Prop) [DecidablePred P] :
      #{v | P v}=∑ v, if P v then (1:ℕ) else 0 := by rw [sum_boole,Nat.cast_id]
  have h (v) : beamPacket (fun i => x i+w) c G u v = beamPacket x c G u (v+w) := by
    simp only [beamPacket,show ∀ i, v+(x i+w)=v+w+x i from fun _ => by ring]
  unfold beamMass
  rw [y,y]
  exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun v => by
    rw [h];rfl

variable [CharP K 3] {x : Fin 6 → K}

/-- Every nonzero affine packet from ordered pairs on a fixed six-return
has at least thirty nonzero entries. Both its constant and its pair weights
are arbitrary field elements. -/
theorem beam_distance (q : 30≤Fintype.card K) (p : Moments x)
    (i : Function.Injective x) (c : K) (G : K → K → K)
    (h : ∃ u v, beamPacket x c G u v≠0) :
    30≤beamWeight (beamPacket x c G) := by
  obtain ⟨w,B,C,z⟩ := beam_center p i
  rw [← beam_shift _ _ _ w]
  apply beam_bound _ (beam_tests q z c G)
  obtain ⟨u,v,n⟩ := h
  refine ⟨u,v-w,?_⟩
  simpa only [beamPacket,show ∀ j, v-w+(x j+w)=v+x j from fun _ => by ring] using n

end FormalResearch.Discrete.Tight.Packed
