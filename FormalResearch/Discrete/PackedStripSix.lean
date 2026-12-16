import FormalResearch.Discrete.PackedStripEdge

/-!
# A uniform scalar error bound on ordered six-returns
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [Algebra Trice K] [CharP K 3]
  {s : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

omit [CharP K 3] [Algebra Trice K] in
theorem strip_scalar_miss (f : K → Trice) :
    stripMiss 2 (fun z (_ : Fin 1) => f z)=defectTotal f := by
  rw [strip_miss,defect_total]
  change #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧
    ∑ i, (fun _ : Fin 1 => f (x i))=0}=_
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  have e : (∑ i, (fun _ : Fin 1 => f (x i)))=0 ↔ ∑ i, f (x i)=0 := by
    constructor
    · intro d
      simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun d 0
    intro d
    funext j
    simp [Finset.sum_apply,d]
  exact and_congr_right fun _ => and_congr_right fun _ => e

include β in
/-- Of the 2q(q-1)(q-9) ordered six-returns, every quadratic scalar test
misses at least 2q(q-9)(7q-27)/27. The coefficient is sharp at q=81. -/
theorem strip_six_fraction {f : K → Trice} (p : Grade 2 f) :
    2*3^(2*s)*(3^(2*s)-9)*(7*3^(2*s)-27) ≤ 27*defectTotal f := by
  have j := strip_ordered β (s:=2) (l:=2) (f:=fun z (_ : Fin 1) => f z)
    (by intro i h;interval_cases i <;> decide) (fun _ => p)
  rw [strip_scalar_miss,show Fintype.card (StripReturns K 2)=
    2*3^(2*s)*(3^(2*s)-1)*(3^(2*s)-9) by
      have w := six_count (six_even β); rw [orbit_field_size β] at w;exact w] at j
  let q := (3:ℕ)^(2*s)
  have a : 9<q ∨ q≤9 := lt_or_ge _ _
  rcases a with a|a
  · have b : 7*q-27+27=7*q := Nat.sub_add_cancel (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<q-1 by omega)
    have t := congrArg (fun y => 2*q*(q-1)*(q-9)*y) b
    change 2*q*(q-1)*(q-9)*((3^2+1)*q) ≤ 3^1*(3^2*(2*q*(q-1)*(q-9)+
        (q-1)*defectTotal f)+2*q*(q-1)*(q-9)*q) at j
    change (q-1)*(2*q*(q-9)*(7*q-27))≤(q-1)*(27*defectTotal f)
    linarith only [j,t]
  change 2*q*(q-9)*_ ≤ _
  rw [Nat.sub_eq_zero_of_le a,mul_zero,zero_mul]
  exact Nat.zero_le _

end FormalResearch.Discrete.Tight.Packed
