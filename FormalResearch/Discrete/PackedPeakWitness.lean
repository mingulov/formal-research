import FormalResearch.Discrete.PackedPeakPair

/-!
# A simultaneous optimizer in the original six-term predicate
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {T : K →+ Trice} {t i : K}

def peakSide (T : K →+ Trice) (c : K) := peakForm T (-(c^10)) (-(c^28))

omit [Fintype K] [Algebra Trice K] in
theorem peak_side_grade (T : K →+ Trice) (c : K) : Grade 2 (peakSide T c) :=
  peak_grade _ _ _

omit [CharP K 3] [Algebra Trice K] in
theorem peak_side_rep (q : Fintype.card K=729) (T : K →+ Trice) (c : K) :
    PeakRep T (peakSide T c) (c^10) (-(c^28)) := by
  refine peak_rep _ _ ?_
  rw [show (-(c^28))^27= -((c^28)^27) by ring,peak_norm q]

omit [CharP K 3] [Fintype K] [Algebra Trice K] in
theorem peak_copy (T : K →+ Trice) (c : K) :
    peakForm T (c^10) (-(c^28))=fun z => peakQ T (c*z) := by
  funext z
  rw [peakForm,peakQ,mul_pow,mul_pow,neg_mul,← sub_eq_add_neg]

theorem peak_witness (q : Fintype.card K=729) (r : PeakReader T)
    (h : t^3=t+1) (p : i^2= -1) :
    728*defectTotal (peakSide T 1)=Fintype.card (SixReturns K)*188 ∧
    728*stripMiss 2 (peakBundle (peakSide T 1) (peakSide T (peakFactor t i)))=
      Fintype.card (SixReturns K)*32 := by
  have a := peak_cost_one q (peak_side_rep q T 1)
  have b := peak_cost_two q (peak_side_rep q T 1) (peak_side_rep q T (peakFactor t i))
  obtain ⟨c,d⟩ := peak_count q r h p
  simp only [peak_copy,one_mul,c,d] at a b
  constructor <;> omega

end FormalResearch.Discrete.Tight.Packed
