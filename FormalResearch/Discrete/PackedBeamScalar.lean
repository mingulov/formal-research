import FormalResearch.Discrete.PackedBeamSquare

/-!
# Thirty misses on every nonempty affine seed orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {x : Fin 6 → K}

abbrev BeamMiss (x : Fin 6 → K) (f : K → Trice) :=
  {p : Kˣ × K // ∑ i, f (beamPoint x p i)=0}

/-- A ternary function either detects the entire affine orbit, or misses
at least 30 parameter pairs. The assertion concerns parameters, before
quotienting by any symmetries of the seed. -/
theorem beam_scalar (q : 30≤Fintype.card K) (p : Moments x) (i : Function.Injective x)
    (f : K → Trice) (h : ∃ v z, z≠0 ∧ ∑ j, f (z*(x j+v))=0) :
    30≤Fintype.card (BeamMiss x f) := by
  obtain ⟨v,z,n,m⟩ := h
  let u := Units.mk0 z⁻¹ (inv_ne_zero n)
  have e : beamPacket x 1 (beamColor f) u v≠0 := by
    apply (beam_color (x:=x) f (u,v)).mpr
    change ∑ j, f ((z⁻¹)⁻¹*(x j+v))=0
    rwa [inv_inv]
  have d := beam_distance q p i 1 (beamColor f) ⟨u,v,e⟩
  rw [beam_weight,Fintype.card_subtype] at d
  unfold BeamMiss
  rw [Fintype.card_subtype]
  have w (t : Kˣ × K) : beamPacket x 1 (beamColor f) t.1 t.2≠0 ↔
      ∑ j, f (beamPoint x t j)=0 := beam_color f t
  simpa only [w] using d

theorem beam_choose (q : 30≤Fintype.card K) (p : Moments x) (i : Function.Injective x)
    (f : K → Trice) (h : ∃ v z, z≠0 ∧ ∑ j, f (z*(x j+v))=0) :
    ∃ P : Fin 30 → Kˣ × K, Function.Injective P ∧ ∀ j, ∑ s, f (beamPoint x (P j) s)=0 := by
  let e := (Fintype.equivFin (BeamMiss x f)).symm
  let m := beam_scalar q p i f h
  let g (j : Fin 30) := e (Fin.castLE m j)
  refine ⟨fun j => (g j).val,?_,fun j => (g j).property⟩
  intro a b d
  have y : g a=g b := Subtype.ext d
  have r := congrArg Fin.val (e.injective y)
  exact Fin.ext r

end FormalResearch.Discrete.Tight.Packed
