import FormalResearch.Discrete.PackedBeamWind

/-!
# Affine pair packets and the slot reindexing
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K]

/-- u is the inverse scale; v is the translation before division by u. -/
def beamPacket (x : Fin 6 → K) (c : K) (G : K → K → K) (u : Kˣ) (v : K) :=
  c+∑ t ∈ beamEdges, G ((v+x t.1)/(u:K)) ((v+x t.2)/(u:K))

def beamMove (s : K) (d : Kˣ) : (Kˣ × K) ≃ (Kˣ × K) where
  toFun p := (p.1*d,(d:K)*((p.1:K)*p.2)-s)
  invFun p := (p.1/d,(p.2+s)/(p.1:K))
  left_inv := by
    rintro ⟨u,v⟩
    simp only [mul_div_cancel_right,Units.val_mul,sub_add_cancel,Prod.mk.injEq,true_and]
    field_simp
  right_inv := by
    rintro ⟨u,v⟩
    simp only [div_mul_cancel,Units.val_div_eq_div_val,Prod.mk.injEq,true_and]
    field_simp
    ring

theorem beam_move (s t : K) (d : Kˣ) (e : (d:K)=t-s) (r : Kˣ) (z : K) :
    ((d:K)*((r:K)*z)-s+s)/((r:K)*d)=z ∧
    ((d:K)*((r:K)*z)-s+t)/((r:K)*d)=z+((r:K)⁻¹) := by
  have y : t=s+(d:K) := by rw [e];ring
  rw [y]
  constructor <;> field_simp <;> ring

end FormalResearch.Discrete.Tight.Packed
