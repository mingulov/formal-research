import FormalResearch.Discrete.PackedDefectClassify

/-!
# Every ternary functional is a unique translate of one fixed nonzero reader
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra Trice K] [Fintype K] {k : ℕ}
  (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_reader : ∃ T : K →+ Trice, ∃ x, T x≠0 := by
  have d : 0<k := by
    have a := Fintype.one_lt_card (α:=K)
    rw [orbit_field_size β] at a
    by_contra! h
    rw [show k=0 by omega,pow_zero] at a
    omega
  let i : Fin k := ⟨0,d⟩
  let T : K →+ Trice :=
    ⟨⟨fun z => β z i,by simp⟩,by intros;simp⟩
  refine ⟨T,β.symm (fun _ => 1),?_⟩
  change β (β.symm (fun _ => 1)) i≠0
  rw [β.apply_symm_apply]
  exact one_ne_zero

omit [Algebra Trice K] [Fintype K] in
theorem strip_separate {T : K →+ Trice} (t : ∃ x, T x≠0) {a b : K}
    (e : ∀ z, T (a*z)=T (b*z)) : a=b := by
  obtain ⟨x,h⟩ := t
  by_contra d
  apply h
  let z := x/(a-b)
  have m : (a-b)*z=x := mul_div_cancel₀ x (sub_ne_zero.mpr d)
  rw [← m,sub_mul,map_sub,e,sub_self]

omit [Fintype K] in
theorem strip_basis (f g : K →+ Trice)
    (e : ∀ i, f (β.symm (Pi.single i 1))=g (β.symm (Pi.single i 1))) :
    ∀ z, f z=g z := by
  let A := (algebraMap Trice K).toAddMonoidHom
  have t : ∀ z, A (f z)=A (g z) :=
    norm_coordinates β (A.comp f) (A.comp g) (fun i => congrArg A (e i))
  exact fun z => (algebraMap Trice K).injective (t z)

omit [Algebra Trice K] [Fintype K] in
def stripTest (T : K →+ Trice) (a : K) : K →+ Trice :=
  ⟨⟨fun z => T (a*z),by simp⟩,by intro x y;simp [mul_add]⟩

include β in
theorem strip_dual (T : K →+ Trice) (t : ∃ x, T x≠0) (f : K →+ Trice) :
    ∃ a : K, ∀ z, T (a*z)=f z := by
  let E (a : K) (i : Fin k) := T (a*β.symm (Pi.single i 1))
  have p : Function.Injective E := by
    intro a b h
    exact strip_separate t (strip_basis β (stripTest T a) (stripTest T b) (congrFun h))
  have q := (Fintype.bijective_iff_injective_and_card E).mpr ⟨p,Fintype.card_congr β.toEquiv⟩
  obtain ⟨a,h⟩ := q.surjective (fun i => f (β.symm (Pi.single i 1)))
  exact ⟨a,strip_basis β (stripTest T a) f (congrFun h)⟩

end FormalResearch.Discrete.Tight.Packed
