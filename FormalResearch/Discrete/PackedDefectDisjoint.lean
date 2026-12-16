import FormalResearch.Discrete.PackedDefectGap

/-!
# Distinct projective norm tests have disjoint zero sets
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

theorem defect_projective (q : Fintype.card K=81) (B C : normFixed K 2 →+ Trice)
    (a : DefectSlope K) (h : B (defectRoot a)=C (defectRoot a)) (p : B (defectRoot a)≠0)
    (d : ∃ b, B (defectRoot b)≠C (defectRoot b)) :
    ∀ b, B (defectRoot b)=0 → C (defectRoot b)≠0 := by
  have w : ∃ a, C (defectRoot a)≠0 := ⟨a,h ▸ p⟩
  have y : ∃ a, (B+C) (defectRoot a)≠0 := by
    refine ⟨a,?_⟩
    rw [AddMonoidHom.add_apply,← h]
    exact (show ∀ t : Trice, t≠0 → t+t≠0 by decide) _ p
  have z : ∃ a, (B-C) (defectRoot a)≠0 := by
    obtain ⟨b,t⟩ := d
    exact ⟨b,by rw [AddMonoidHom.sub_apply];exact sub_ne_zero.mpr t⟩
  let T (x : Trice) := if x=0 then (1:ℕ) else 0
  have e (F : normFixed K 2 →+ Trice) (j : ∃ a, F (defectRoot a)≠0) :
      ∑ b, T (F (defectRoot b))=4 := by
    simp only [T,sum_boole,Nat.cast_id,defect_kernel_exact q F j]
  have l (b : DefectSlope K) :
      T (B (defectRoot b))+T (C (defectRoot b))+T ((B+C) (defectRoot b))+
      T ((B-C) (defectRoot b)) =
      1 + 3 * (if B (defectRoot b)=0 ∧ C (defectRoot b)=0 then 1 else 0) := by
    rw [AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
    exact (show ∀ x y, T x+T y+T (x+y)+T (x-y)=
      1 + 3 * (if x=0 ∧ y=0 then 1 else 0) by unfold T;decide) _ _
  have t := sum_congr (s₁:=univ) rfl (fun b _ => l b)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,e B ⟨a,p⟩,e C w,e (B+C) y,e (B-C) z,
    sum_add_distrib,sum_const,card_univ,defect_slope_count q,← mul_sum,sum_boole,Nat.cast_id] at t
  intro b u v
  have g : 0<#{x | B (defectRoot x)=0 ∧ C (defectRoot x)=0} :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,u,v⟩⟩
  change 16=16+3*#{x | B (defectRoot x)=0 ∧ C (defectRoot x)=0} at t
  omega

end FormalResearch.Discrete.Tight.Packed
