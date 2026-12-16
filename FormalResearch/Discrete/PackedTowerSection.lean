import FormalResearch.Discrete.PackedTowerMoment

/-!
# A linear choice of Artin–Schreier preimages
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K]

theorem tower_section (K : Type) [Field K] [Algebra Trice K] [Fintype K] :
    ∃ (L : K →ₗ[Trice] Signal 1) (R : K →ₗ[Trice] K),
      ∀ x, L x=0 → (R x)^3-R x=x := by
  obtain ⟨L,h⟩ := plane_functional K
  let g : K →ₗ[Trice] K := (FiniteField.frobeniusAlgHom Trice K).toLinearMap - LinearMap.id
  have f (x : K) : g x=x^3-x := by
    change x^(Fintype.card Trice)-x=_
    rw [show Fintype.card Trice=3 from ZMod.card _]
  have s : Function.Surjective g.rangeRestrict := by
    rintro ⟨y,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨r,t⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    (LinearMap.range_eq_top.mpr s)
  obtain ⟨R,v⟩ := LinearMap.exists_extend r
  refine ⟨L,R,fun x a => ?_⟩
  obtain ⟨z,u⟩ := (h _).mp a
  let w : LinearMap.range g := ⟨x,z,(f z).trans u⟩
  have y : R x=r w := LinearMap.congr_fun v w
  rw [y,← f]
  exact congrArg Subtype.val (LinearMap.congr_fun t w)

end FormalResearch.Discrete.Tight.Packed
