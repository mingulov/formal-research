import FormalResearch.Discrete.PackedPeakSmall

/-!
# Exact zero counts for the two chosen forms
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
    {i t : K} {T : K →+ Trice}

def peakZeros {V : Type} [Fintype V] (f g : V → Trice) :=
  ∑ y, if f y=0 ∧ g y=0 then 1 else 0

theorem peak_count (q : Fintype.card K=729) (r : PeakReader T)
    (h : t^3=t+1) (p : i^2= -1) :
    stripMass (peakQ T) 0=189 ∧
    peakZeros (peakQ T) (fun z => peakQ T (peakFactor t i*z))=33 := by
  let E := peakPrepare.trans (Equiv.ofBijective _ (peak_bijective q h p))
  have e (x : PeakFour × PeakPair) : peakQ T (E x)=peakLeft x.1 ∧
      peakQ T (peakFactor t i*E x)=x.2.1^2+x.2.2^2+peakRight x.1 :=
    peak_two r h p x
  constructor
  · unfold stripMass
    rw [← E.sum_comp,Fintype.sum_prod_type]
    have y (x : PeakFour) :
        (∑ z : PeakPair, stripWeight (peakQ T (E (x,z))) 0)=9*peakPoint x := by
      simp only [(e _).1,sum_const,card_univ,PeakPair,Fintype.card_prod,
        show Fintype.card Trice=3 from ZMod.card _,nsmul_eq_mul,Nat.cast_id]
      rfl
    rw [sum_congr rfl (fun x _ => y x),← mul_sum,peak_point]
    rfl
  unfold peakZeros
  rw [← E.sum_comp,Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl ?_) peak_both
  intro x _
  by_cases a : peakLeft x=0
  · simp only [(e _).1,(e _).2,a,true_and,peakBoth,if_true,peakTail]
  simp only [(e _).1,a,false_and,if_false,sum_const_zero,peakBoth]

end FormalResearch.Discrete.Tight.Packed
