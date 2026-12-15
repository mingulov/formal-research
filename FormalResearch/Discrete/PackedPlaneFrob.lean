import FormalResearch.Discrete.PackedPlaneColors

/-!
# Every alternating Frobenius determinant occurs

Modulo the image of y ↦ y³−y the expression w x⁴ is one ternary
quadratic form. A nonzero isotropic x yields u=1/x and v=y/x.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K]

theorem plane_functional (K : Type) [Field K] [Algebra Trice K] [Fintype K] :
    ∃ L : K →ₗ[Trice] Signal 1, ∀ x, L x = 0 ↔ ∃ y : K, y^3-y = x := by
  let g : K →ₗ[Trice] K := (FiniteField.frobeniusAlgHom Trice K).toLinearMap - LinearMap.id
  have f (x : K) : g x = x^3-x := by
    change x^(Fintype.card Trice)-x = _
    rw [show Fintype.card Trice = 3 from ZMod.card _]
  have e : LinearMap.ker g = LinearMap.range (Algebra.linearMap Trice K) := by
    ext x
    rw [LinearMap.mem_ker,f,LinearMap.mem_range]
    constructor
    · intro h
      rw [show x^3-x = x*(x^2-1) by ring,mul_eq_zero,sub_eq_zero,sq_eq_one_iff] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
      exact ⟨-1,by simp⟩
    rintro ⟨a,rfl⟩
    rw [Algebra.linearMap_apply,← map_pow]
    have t : a^3 = a := ZMod.pow_card a
    rw [t,sub_self]
  let W := LinearMap.range g
  have d : Module.finrank Trice (K ⧸ W) = 1 := by
    have t := g.finrank_range_add_finrank_ker
    have j : Function.Injective (Algebra.linearMap Trice K) := (algebraMap Trice K).injective
    rw [e,LinearMap.finrank_range_of_inj j,Module.finrank_self] at t
    have b := W.finrank_quotient_add_finrank
    unfold W at b ⊢
    omega
  let β := (Module.finBasisOfFinrankEq Trice (K ⧸ W) d).equivFun
  refine ⟨β.toLinearMap.comp W.mkQ,?_⟩
  intro x
  change β (W.mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff β β.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change (∃ y, g y = x) ↔ _
  simp only [f]

variable [CharP K 3]

omit [Fintype K] [Algebra Trice K] in
theorem plane_power (w x y : K) :
    w*(x+y)^4+w*(x-y)^4 = -(w*x^4+w*y^4) := by
  rw [show (x+y)^4=(x+y)^3*(x+y) by ring,show (x-y)^4=(x-y)^3*(x-y) by ring,
    add_pow_char x y 3,sub_pow_char x y,← plane_double]
  ring

theorem plane_determinant (h : 9 < Fintype.card K) (w : K) :
    ∃ u v : K, u*v^3-u^3*v = w := by
  obtain ⟨L,g⟩ := plane_functional K
  let Q (x : K) := L (w*x^4) 0
  have q : PlaneQuad Q := by
    intro x y
    have t := congrArg L (plane_power w x y)
    rw [map_add,map_neg,map_add] at t
    exact congrFun t 0
  obtain ⟨x,p,e⟩ := plane_isotropic Q q h
  have a : L (w*x^4) = 0 := by
    funext i
    rw [Subsingleton.elim i 0]
    exact e
  obtain ⟨y,b⟩ := (g _).mp a
  refine ⟨1/x,y/x,?_⟩
  rw [← (div_eq_iff (pow_ne_zero 4 p)).mpr b]
  field_simp

end FormalResearch.Discrete.Tight.Packed
