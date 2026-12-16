import FormalResearch.Discrete.PackedDefectDisjoint

/-!
# The even part of a cubic profile is a projective norm test
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {u : Kˣ} {f g : K → Trice}

def defectFlip (a : DefectSlope K) : DefectSlope K :=
  ⟨-a.val,by rw [show (-a.val)^16=a.val^16 by ring,a.property]⟩

theorem defect_flip (a : DefectSlope K) : defectFlip (defectFlip a)=a :=
  Subtype.ext (neg_neg _)

abbrev defectValue (u : Kˣ) (f : K → Trice) (a : DefectSlope K) :=
  defectOrbit u f a 0

theorem defect_neg (a : DefectSlope K) :
    defectValue u (fun z => f (-z)) a=defectValue u f (defectFlip a) := by
  have h : defectScale (defectFlip a)= -defectScale a := by
    change -((-a.val)^13) = -(-a.val^13)
    ring
  simp only [defectValue,defectOrbit,defectPoint,h,neg_mul,add_zero]

theorem defect_sub (p : Grade 3 f) (t : Grade 3 g) :
    Grade 3 (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact grade_add p (grade_push t Neg.neg (by intros;abel))

variable [CharP K 3] [Fintype K] [Algebra Trice K] (β : K ≃ₗ[Trice] Signal 4)

omit [Algebra Trice K] [Fintype K] in
theorem defect_flip_ne (a : DefectSlope K) : defectFlip a ≠ a := by
  intro h
  have e : -a.val=a.val := congrArg Subtype.val h
  have w : a.val + a.val=0 := neg_eq_iff_add_eq_zero.mp e
  rw [plane_double,neg_eq_zero] at w
  have p := a.property
  simp [w] at p

include β in
theorem defect_even (r : orderOf u=5) (p : Grade 3 f) :
    ∃ B : normFixed K 2 →+ Trice, ∀ a,
      defectValue u f a+defectValue u f (defectFlip a) = B (defectRoot a) := by
  let G (x : K) := f x+f (-x)
  have h : Grade 2 G := by
    refine grade_reflect (a:=0) (grade_add p
      (grade_pull p (fun x => -x) (by intros;abel))) ?_
    intro x
    simp only [G,zero_sub,neg_neg,neg_sq,one_pow,one_mul,add_comm]
  obtain ⟨B,w⟩ := defect_quadratic_map β r h
  refine ⟨B,?_⟩
  intro a
  rw [← defect_neg,← w a 0]
  simp only [G,defectValue,defectOrbit,sum_add_distrib]

omit [CharP K 3] in
include β in
theorem defect_odd_square (r : orderOf u=5) (p : Grade 3 f) (t : Grade 3 g) :
    ∑ a, (defectValue u f a-defectValue u f (defectFlip a)-
      (defectValue u g a-defectValue u g (defectFlip a)))^2=0 := by
  have j {w : K → Trice} (d : Grade 3 w) :=
    defect_sub d (grade_pull d (fun x => -x) (by intros;abel))
  have h := defect_square β r (defect_sub (j p) (j t)) 0
  simp only [← defect_neg]
  simp only [defectValue,defectOrbit,sum_sub_distrib] at h ⊢
  exact h

end FormalResearch.Discrete.Tight.Packed
