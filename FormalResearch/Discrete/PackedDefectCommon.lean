import FormalResearch.Discrete.PackedDefectParity

/-!
# Optimal cubic profiles missing the same class share their even part
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f g : K → Trice} {a : DefectSlope K}

def DefectMarked (u : Kˣ) (f : K → Trice) (a : DefectSlope K) :=
  ∀ b, defectValue u f b=0 ↔ b=a

include β in
theorem defect_common (r : orderOf u=5) (p : Grade 3 f) (q : Grade 3 g)
    (v : DefectMarked u f a) (w : DefectMarked u g a)
    (e : defectValue u f (defectFlip a) = defectValue u g (defectFlip a)) :
    ∃ B : normFixed K 2 →+ Trice, B (defectRoot a)≠0 ∧ ∀ b,
      defectValue u f b+defectValue u f (defectFlip b)=B (defectRoot b) ∧
      defectValue u g b+defectValue u g (defectFlip b)=B (defectRoot b) := by
  obtain ⟨B,j⟩ := defect_even β r p
  obtain ⟨C,k⟩ := defect_even β r q
  have t : Fintype.card K=81 := orbit_field_size β
  have h : B (defectRoot a)=C (defectRoot a) := by
    rw [← j,← k,(w a).mpr rfl,(v a).mpr rfl,e]
  have z : B (defectRoot a)≠0 := by
    rw [← j,(v a).mpr rfl,zero_add]
    exact (v _).not.mpr (defect_flip_ne a)
  refine ⟨B,z,?_⟩
  by_cases d : ∀ b, B (defectRoot b)=C (defectRoot b)
  · exact fun b => ⟨j b,(k b).trans (d b).symm⟩
  push Not at d
  have x := defect_projective t B C a h z d
  let T (y : Trice) := if y=0 then (1:Trice) else 0
  have l (b) :
      (defectValue u f b-defectValue u f (defectFlip b)-
        (defectValue u g b-defectValue u g (defectFlip b)))^2 =
        T (B (defectRoot b))+T (C (defectRoot b)) := by
    have y := x b
    rw [← j,← k] at y ⊢
    by_cases n₁ : b=a
    · subst b
      simp [T,(v a).mpr rfl,(w a).mpr rfl,e,(w _).not.mpr (defect_flip_ne a)]
    by_cases m : defectFlip b=a
    · have n : b=defectFlip a := by rw [← m,defect_flip]
      rw [m,n]
      simp [T,(v a).mpr rfl,(w a).mpr rfl,e,(w _).not.mpr (defect_flip_ne a)]
    exact (show ∀ i j k l : Trice, i≠0 → j≠0 → k≠0 → l≠0 → (i+j=0 → k+l≠0) →
      (i-j-(k-l))^2=T (i+j)+T (k+l) by unfold T;decide)
      _ _ _ _ ((v _).not.mpr n₁) ((v _).not.mpr m)
      ((w _).not.mpr n₁) ((w _).not.mpr m) y
  have s := defect_odd_square β r p q
  have c : C (defectRoot a)≠0 := h ▸ z
  rw [sum_congr rfl (fun b _ => l b),sum_add_distrib] at s
  simp only [T,sum_boole,defect_kernel_exact t B ⟨a,z⟩,
    defect_kernel_exact t C ⟨a,c⟩] at s
  exact ((by decide : ((4:ℕ):Trice)+4≠0) s).elim

end FormalResearch.Discrete.Tight.Packed
