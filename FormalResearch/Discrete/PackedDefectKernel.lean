import FormalResearch.Discrete.PackedDefectFiber

/-!
# Moving in one direction forces at least twelve variable slopes
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

theorem defect_kernel (q : Fintype.card K=81) (B : normFixed K 2 →+ Trice)
    (t : ∃ a, B (defectRoot a)≠0) :
    #{a : DefectSlope K | B (defectRoot a)=0} ≤ 4 := by
  obtain ⟨a,p⟩ := t
  have s : Fintype.card (normFixed K 2)=9 :=
    six_nine (K:=K) (by rw [q];decide)
  have e := defect_affine_count B (defectRoot a) p (fun _ => map_add B _ _)
  let Z := univ.filter (fun y : normFixed K 2 => B y=0)
  have h : Z.card=3 := by
    simp only [sum_boole,Nat.cast_id,s] at e
    unfold Z
    omega
  let W := univ.filter (fun v : DefectSlope K => B (defectRoot v)=0)
  have g : (W : Set (DefectSlope K)).MapsTo defectRoot (Z.erase 0) := by
    intro x hx
    exact mem_erase.mpr ⟨defect_root_nonzero x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  change W.card≤4
  rw [card_eq_sum_card_fiberwise g]
  refine (sum_le_sum (fun y _ => defect_root_fiber W y)).trans ?_
  rw [sum_const,card_erase_of_mem (by simp [Z] : 0∈Z),h]
  decide

end FormalResearch.Discrete.Tight.Packed
