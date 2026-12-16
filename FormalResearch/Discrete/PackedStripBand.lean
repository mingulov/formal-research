import FormalResearch.Discrete.PackedStripPair

/-!
# The forbidden band on either end of the Frobenius cycle
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] {k s l : ℕ}

def StripGap (x : ι → K) (s : ℕ) := ∀ j<s, ∑ i, x i^(3^j+1)=0

omit [CharP K 3] [Fintype K] in
theorem strip_gap {x : ι → K} (m : Moments x) (h : ∀ j<s, 3^j+3≤Fintype.card ι) :
    StripGap x s := fun j e => m _ (h j e)

theorem strip_band (q : Fintype.card K=3^k) {x : ι → K} (h : StripGap x s)
    (c : Fin k → K) (j : Fin k) (d : stripCoeff x c j≠0) : s≤j.val ∧ j.val+s≤k := by
  have z : ∑ i, x i^(3^j.val+1)≠0 := right_ne_zero_of_mul d
  have t : s≤j.val := le_of_not_gt (fun p => z (h _ p))
  refine ⟨t,?_⟩
  by_contra! p
  have e : (∑ i, x i^(3^j.val+1))^(3^(k-j.val))=0 := by
    rw [sum_pow_char_pow 3 (k-j.val)]
    refine Eq.trans ?_ (h (k-j.val) (by omega))
    apply sum_congr rfl
    intro i _
    rw [pow_succ,mul_pow,← pow_mul,← pow_add 3,Nat.add_sub_of_le j.isLt.le,
      ← q,FiniteField.pow_card,pow_succ,mul_comm]
  exact pow_ne_zero _ z e

def stripSamples {V : Type} [AddCommGroup V] (x : ι → K) (f : K → V) (z : K) :=
  ∑ i, f (z*x i)

omit [CharP K 3] [Fintype K] in
theorem strip_normal (v : Fintype.card ι=3*l) (x : ι → K) (f : K → Trice) :
    stripSamples x (fun y => f y-f 0)=stripSamples x f := by
  funext z
  simp only [stripSamples,sum_sub_distrib,sum_const,card_univ,v,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul,sub_zero]

omit [CharP K 3] [Fintype K] in
theorem strip_even (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    {f : K → Trice} (p : Grade 2 f) (z : K) :
    stripSamples x f (-z)=stripSamples x f z := by
  have e : Grade 1 (fun y => f y-f (-y)) := by
    refine grade_reflect (a:=0) ?_ ?_
    · simp only [sub_eq_add_neg]
      exact grade_add p (grade_push (grade_pull p (fun y => -y) (by intros;abel))
        Neg.neg (by intros;abel))
    intro y
    simp only [zero_sub,neg_neg,pow_one,neg_one_mul,neg_sub]
  have a := six_affine v _ (six_scale m z) e
  rw [sum_sub_distrib] at a
  simpa only [stripSamples,neg_mul] using (sub_eq_zero.mp a).symm

end FormalResearch.Discrete.Tight.Packed
