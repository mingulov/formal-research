import FormalResearch.Discrete.PackedBeamExact

/-!
# A scalar miss is an ordered-pair packet
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K}

/-- The off-diagonal weights agree with the negative square.
The diagonal terms are zero and six vanishes in the field. -/
theorem beam_square (y : Fin 6 → K) :
    1+(∑ t ∈ beamEdges, (y t.1^2-y t.1*y t.2))=1-(∑ i, y i)^2 := by
  have e : (6:K)=0 := by
    have r : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
    linear_combination 2*r
  rw [beam_split,Fintype.sum_prod_type]
  simp only [sq,sub_self,sum_const_zero,sub_zero,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,e,zero_mul,← mul_sum,
    ← Finset.sum_mul]
  ring

def beamPoint (x : Fin 6 → K) (p : Kˣ × K) (i : Fin 6) :=
  (p.1:K)⁻¹*(x i+p.2)

def beamColor [Algebra Trice K] (f : K → Trice) (a b : K) :=
  algebraMap Trice K (f a)^2 - algebraMap Trice K (f a)*algebraMap Trice K (f b)

variable [Algebra Trice K]

theorem beam_color (f : K → Trice) (p : Kˣ × K) :
    beamPacket x 1 (beamColor f) p.1 p.2≠0 ↔ ∑ i, f (beamPoint x p i)=0 := by
  let L := algebraMap Trice K
  let A := ∑ i, f (beamPoint x p i)
  have y (i : Fin 6) : (p.2+x i)/(p.1:K)=beamPoint x p i := by
    rw [beamPoint,div_eq_inv_mul,add_comm]
  simp only [beamPacket,y,beamColor]
  have v := beam_square (fun i => L (f (beamPoint x p i)))
  rw [← map_sum] at v
  rw [v]
  change 1-(L A)^2≠0 ↔ A=0
  constructor
  · intro h
    by_contra b
    have n := (map_ne_zero_iff L L.injective).mpr b
    have w : L A*(1-(L A)^2)=0 := by
      rw [mul_sub,mul_one,← pow_succ',← map_pow,ZMod.pow_card,sub_self]
    exact mul_ne_zero n h w
  intro g
  rw [g,map_zero,zero_pow (by decide),sub_zero]
  exact one_ne_zero

end FormalResearch.Discrete.Tight.Packed
