import FormalResearch.Discrete.PackedDefectSame

/-!
# Uniqueness of every optimal cubic aggregate up to sign
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f g : K → Trice} {a : DefectSlope K}

def DefectTargets (f : K → Trice) (a : DefectSlope K) :=
  ∀ x : SixReturns K, ∑ i, f (x.val i)=0 ↔ ∑ i, x.val i^5=a.val

omit [Algebra Trice K] [Fintype K] in
theorem defect_marks (r : orderOf u=5) (m : DefectTargets f a) : DefectMarked u f a := by
  intro b
  have e := m (defectBuild r (b,0,Equiv.refl _))
  rw [(defect_read r _).1] at e
  exact e.trans Subtype.val_inj

include β in
theorem defect_lift_profile (r : orderOf u=5) (p : Grade 3 f) (m : DefectTargets f a)
    (b : DefectSlope K) (v : K) (σ : Equiv.Perm (Fin 6)) :
    ∑ i, f ((defectBuild r (b,v,σ)).val i)=defectValue u f b := by
  refine (Fintype.sum_equiv σ _ (fun i => f (defectPoint u b v i)) (fun _ => rfl)).trans ?_
  by_contra d
  have h := defect_move β r p b v d
  rw [defect_exact (orbit_field_size β) r f a m] at h
  omega

include β in
theorem defect_unique (p : Grade 3 f) (q : Grade 3 g)
    (m : DefectTargets f a) (n : DefectTargets g a) :
    ∃ c : Trice, (c=1 ∨ c= -1) ∧ ∀ x : SixReturns K,
      ∑ i, f (x.val i)=c * ∑ i, g (x.val i) := by
  have t : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [t];decide)
  have b := defect_marks r m
  have d := defect_marks r n
  have e := defect_flip_ne a
  have z := (b _).not.mpr e
  have j := (d _).not.mpr e
  let c := defectValue u f (defectFlip a)/defectValue u g (defectFlip a)
  have y : c≠0 := div_ne_zero z j
  let H (x : K) := c*g x
  have h : Grade 3 H := grade_push q (c * ·) (fun _ _ => mul_sub _ _ _)
  have w : DefectTargets H a := by
    intro x
    simp only [H,← mul_sum,mul_eq_zero,y,false_or,n x]
  have i : defectValue u f (defectFlip a)=defectValue u H (defectFlip a) := by
    change _= ∑ t, c*g (defectPoint u (defectFlip a) 0 t)
    rw [← mul_sum]
    exact (div_mul_cancel₀ _ j).symm
  have L := defect_same β r p h b (defect_marks r w) i
  refine ⟨c,(show ∀ t : Trice, t≠0 → t=1 ∨ t= -1 by decide) _ y,?_⟩
  intro x
  obtain ⟨⟨b,v,σ⟩,rfl⟩ := (defect_chart t r).surjective x
  rw [defect_lift_profile β r p m,L,← defect_lift_profile β r h w b v σ]
  exact (mul_sum _ _ _).symm

end FormalResearch.Discrete.Tight.Packed
