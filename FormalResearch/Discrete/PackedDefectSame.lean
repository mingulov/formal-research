import FormalResearch.Discrete.PackedDefectCommon

/-!
# The even part determines the complete minimal cubic profile
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f g : K → Trice} {a : DefectSlope K}

include β in
theorem defect_same (r : orderOf u=5) (p : Grade 3 f) (q : Grade 3 g)
    (v : DefectMarked u f a) (w : DefectMarked u g a)
    (e : defectValue u f (defectFlip a) = defectValue u g (defectFlip a)) :
    ∀ b, defectValue u f b=defectValue u g b := by
  obtain ⟨B,t,h⟩ := defect_common β r p q v w e
  have s : Fintype.card K=81 := orbit_field_size β
  let M := univ.filter (fun b => ¬defectValue u f b-defectValue u g b=0)
  let Z := univ.filter (fun b => B (defectRoot b)=0)
  have z : Z.card=4 := defect_kernel_exact s B ⟨a,t⟩
  have c : M ⊆ Z := by
    intro b m
    have n := (mem_filter.mp m).2
    have d : b≠a := by intro l;subst b;apply n;rw [(v a).mpr rfl,(w a).mpr rfl,sub_self]
    have j : defectFlip b≠a := by
      intro l
      have k : b=defectFlip a := by rw [← l,defect_flip]
      apply n
      rw [k,e,sub_self]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (h b).1]
    exact (show ∀ i j k l : Trice, i≠0 → j≠0 → k≠0 → l≠0 → i+j=k+l → ¬i-k=0 →
      i+j=0 by decide) _ _ _ _ ((v _).not.mpr d) ((v _).not.mpr j)
      ((w _).not.mpr d) ((w _).not.mpr j) ((h b).1.trans (h b).2.symm) n
  have l := card_filter_add_card_filter_not (s:=univ)
    (fun b => defectValue u f b-defectValue u g b=0)
  rw [card_univ,defect_slope_count s] at l
  have j : #{b | defectValue u f b-defectValue u g b=0} % 3 = 1 := by
    have m := defect_columns β r (defect_sub p q) 0
    simp only [defectValue,defectOrbit,sum_sub_distrib] at m ⊢
    exact m
  intro b
  by_contra d
  have k : 0 < M.card := card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr d⟩⟩
  have g₁ := card_le_card c
  have g₂ : (Z \ M).card=1 := by
    rw [card_sdiff_of_subset c]
    unfold M at g₁ k ⊢
    omega
  obtain ⟨x,y⟩ := card_eq_one.mp g₂
  have n : x∈Z \ M := by rw [y];exact mem_singleton_self _
  have m : defectFlip x∈Z \ M := by
    have w : B (defectRoot x)=0 := (mem_filter.mp (mem_sdiff.mp n).1).2
    have d : defectValue u f x=defectValue u g x := by
      have v := (mem_sdiff.mp n).2
      simpa [M,sub_eq_zero] using v
    have r : defectValue u f (defectFlip x)=defectValue u g (defectFlip x) := by
      have a := (h x).1.trans (h x).2.symm
      rw [d] at a
      exact add_left_cancel a
    have z' : defectRoot (defectFlip x)=defectRoot x := Subtype.ext (by
      change -((-x.val)^2)= -(x.val^2)
      rw [neg_sq])
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [z',w]⟩,by simp [M,r]⟩
  rw [y,mem_singleton] at m
  exact defect_flip_ne x m

end FormalResearch.Discrete.Tight.Packed
