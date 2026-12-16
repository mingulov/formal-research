import FormalResearch.Discrete.PackedPeakTwo

/-!
# Counting the remaining four ternary coordinates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

def peakTail (z : Trice) : ℕ :=
  ∑ y : PeakPair, if y.1^2+y.2^2+z=0 then 1 else 0

def peakPoint (u : PeakFour) : ℕ := if peakLeft u=0 then 1 else 0

def peakBoth (u : PeakFour) : ℕ := if peakLeft u=0 then peakTail (peakRight u) else 0

theorem peak_sum (f : Trice → ℕ) : ∑ i, f i=f 0+f 1+f (-1) := by
  have e : (univ : Finset Trice)={0,1,-1} := by decide
  rw [e,sum_insert (by decide : (0:Trice)∉({(1:Trice),(-1:Trice)} : Finset Trice)),
    sum_insert (by decide : (1:Trice)∉({(-1:Trice)} : Finset Trice)),sum_singleton,add_assoc]

theorem peak_tail (b : Trice) : peakTail b=if b=0 then 1 else 4 := by
  simp only [peakTail,PeakPair,Fintype.sum_prod_type,peak_sum]
  revert b
  decide

theorem peak_point : (∑ x, peakPoint x)=21 := by
  simp only [PeakFour,Fintype.sum_prod_type,peak_sum]
  decide

theorem peak_both : (∑ x, peakBoth x)=33 := by
  simp only [PeakFour,Fintype.sum_prod_type,peak_sum,peakBoth,peak_tail]
  decide

end FormalResearch.Discrete.Tight.Packed
