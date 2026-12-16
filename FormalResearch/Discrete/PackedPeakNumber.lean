import FormalResearch.Discrete.PackedPeakRoster

/-!
# Exactly 728 optimal vectors among 19,683 aggregate profiles
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 6)

include β in
theorem peak_norm_size (B : normFixed K 3) :
    (∑ x : K, if x^28=B.val^10 ∧ B.val≠0 then 1 else 0) =
      if B=0 then 0 else 28 := by
  by_cases a : B=0
  · simp [a]
  have n : B.val≠0 := fun h => a (Subtype.ext h)
  let b : normFixed K 3 := ⟨B.val^10,show (B.val^10)^27=B.val^10 by
    rw [pow_right_comm,show B.val^27=B.val from B.property]⟩
  have w : (0 : normFixed K 3)≠b := fun h => pow_ne_zero 10 n (congrArg Subtype.val h.symm)
  let N := normSymbol (s:=3) β
  have q : Fintype.card K=27^2 := orbit_field_size β
  have r : Fintype.card (normFixed K 3)=27 := strip_fixed (s:=3) (l:=5) β (by decide) (by decide)
  have m (x) : N x=0 ↔ x=0 := by
    constructor
    · intro y
      by_contra e
      exact pow_ne_zero 28 e (congrArg Subtype.val y)
    intro y
    apply Subtype.ext
    change x^28=0
    simp [y]
  have y := strip_fiber_exact q r N m (fun _ _ h => congrArg Subtype.val h) b
  rw [stripWeight,if_neg w,mul_zero,add_zero] at y
  have e (x) : N x=b ↔ x^28=B.val^10 := Subtype.ext_iff
  simp only [stripMass,stripWeight,e] at y
  rw [if_neg a]
  refine Eq.trans ?_ y
  apply sum_congr rfl
  intro x _
  split_ifs <;> tauto

include β in
theorem peak_number :
    Fintype.card (PeakProfiles K)=19683 ∧
    #{g : PeakProfiles K | 728*peakProfileMiss g=Fintype.card (SixReturns K)*188}=728 := by
  obtain ⟨T,p⟩ := peak_reader β
  let E := Equiv.ofBijective _ (peak_table β p)
  have c : Fintype.card (normFixed K 3)=27 := strip_fixed (s:=3) (l:=5) β (by decide) (by decide)
  constructor
  · rw [← Fintype.card_congr E,Fintype.card_prod,c,orbit_field_size β];decide
  have y (P : PeakProfiles K → Prop) [DecidablePred P] :
      #{x | P x}=∑ x, if P x then (1:ℕ) else 0 := by rw [sum_boole,Nat.cast_id]
  rw [y,← E.sum_comp,Fintype.sum_prod_type]
  have e (u : PeakCoefficients K) :
      728*peakProfileMiss (E u)=Fintype.card (SixReturns K)*188 ↔
      u.2^28=u.1.val^10 ∧ u.1.val≠0 := peak_table_optimum β p u
  simp only [e,peak_norm_size β]
  have d (B : normFixed K 3) : (if B=0 then 0 else 28)=(if B≠0 then 28 else (0:ℕ)) := by
    by_cases a : B=0 <;> simp [a]
  rw [sum_congr rfl (fun B _ => d B),← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Fintype.card_subtype,Fintype.card_subtype_compl (fun B : normFixed K 3 => B=0),
    Fintype.card_subtype_eq,c]
  decide

end FormalResearch.Discrete.Tight.Packed
