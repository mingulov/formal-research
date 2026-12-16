import FormalResearch.Discrete.PackedBeamOrbit

/-!
# The two unrestricted seed obstructions
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 3] [Algebra Trice F]

theorem beam_pivot (q : Fintype.card F=81) (f : F → Trice) : BeamMany 5 f := by
  obtain ⟨u,r⟩ := orbit_root (K:=F) (b:=5) (by rw [q];decide)
  let G (v : F) := algebraMap Trice F (f v)
  have p : ∀ x, (G x)^3=G x := by intro x;unfold G;rw [← map_pow,ZMod.pow_card]
  obtain ⟨v,z,h,m⟩ := pivot_scalar q r G p
  refine beam_orbit (by omega) (x:=pivotSeed u)
    (orbit_moments (l:=2) r (by decide) (z:=1))
    (orbit_injective (l:=2) r (by decide) (z:=1) one_ne_zero)
    (beam_five F) f ⟨v,z,h,?_⟩
  apply (algebraMap Trice F).injective
  rw [map_sum,map_zero]
  exact m

theorem beam_arc (q : Fintype.card F=729) (f : F → Trice) : BeamMany 1 f := by
  obtain ⟨u,r⟩ := peak_root q
  obtain ⟨i,j⟩ := six_root (K:=F) (by rw [q];decide)
  let G (v : F) := algebraMap Trice F (f v)
  have p : ∀ x, (G x)^3=G x := by intro x;unfold G;rw [← map_pow,ZMod.pow_card]
  obtain ⟨v,z,h,m⟩ := arc_scalar q r j G p
  refine beam_orbit (by omega) (six_seed j u) (arc_seed r j)
    (beam_one q) f ⟨v,z,h,?_⟩
  apply (algebraMap Trice F).injective
  rw [map_sum,map_zero]
  exact m

end FormalResearch.Discrete.Tight.Packed
