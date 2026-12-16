import FormalResearch.Discrete.PackedPeakUniform

/-!
# The orbit law holds for every output width at once
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6) {T : K →+ Trice} {t : ℕ}

def peakForms (T : K →+ Trice) (A B : Fin t → K) (z : K) : Signal t :=
  fun j => peakForm T (A j) (B j) z

omit [Algebra Trice K] in
theorem peak_all (q : Fintype.card K=729) (x : SixReturns K)
    {f : K → Signal t} {A B : Fin t → K} (d : ∀ j, PeakRep T (fun z => f z j) (A j) (B j)) :
    stripMass (stripSamples x.val f) 0=stripMass (peakForms T A B) 0 := by
  obtain ⟨z,n,e,b,g⟩ := peak_uniform q x
  let E := Equiv.mulRight₀ z n
  have u : e≠0 := by rcases b with rfl|rfl <;> simp
  refine Fintype.sum_equiv E _ _ ?_
  intro y
  have p : stripSamples x.val f y=0 ↔ peakForms T A B (E y)=0 := by
    have a (j : Fin t) : stripSamples x.val f y j=e*peakForms T A B (E y) j := by
      rw [stripSamples,Finset.sum_apply]
      exact g _ _ _ _ (d j) y
    simp only [funext_iff,Pi.zero_apply,a,mul_eq_zero,or_iff_right u]
  simp only [stripWeight,p]

omit [Algebra Trice K] in
theorem peak_ordered (q : Fintype.card K=729)
    {f : K → Signal t} {A B : Fin t → K} (d : ∀ j, PeakRep T (fun z => f z j) (A j) (B j)) :
    Fintype.card (SixReturns K)+728*stripMiss 2 f=
      Fintype.card (SixReturns K)*stripMass (peakForms T A B) 0 := by
  have a := strip_orbit 2 f
  rw [q] at a
  refine a.symm.trans ?_
  change (∑ x : SixReturns K, stripMass (stripSamples x.val f) 0)=_
  rw [sum_congr rfl (fun x _ => peak_all q x d),sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

include β in
theorem peak_law (r : PeakReader T) {f : K → Signal t}
    (p : ∀ j, Grade 2 (fun z => f z j)) :
    ∃ A B : Fin t → K, (∀ j, B j^27=B j) ∧
      (∀ x : SixReturns K, ∃ z : K, z≠0 ∧ ∃ e : Trice, (e=1 ∨ e= -1) ∧
        ∀ y j, (∑ i, f (y*x.val i) j)=e*peakForms T A B (y*z) j) ∧
      Fintype.card (SixReturns K)+728*stripMiss 2 f=
        Fintype.card (SixReturns K)*stripMass (peakForms T A B) 0 := by
  have q : Fintype.card K=729 := orbit_field_size β
  choose A B d using fun j => peak_reduce β r (p j)
  refine ⟨A,B,fun j => (d j).1,?_,peak_ordered q d⟩
  intro x
  obtain ⟨z,n,e,b,w⟩ := peak_uniform q x
  exact ⟨z,n,e,b,fun y j => w _ _ _ _ (d j) y⟩

end FormalResearch.Discrete.Tight.Packed
