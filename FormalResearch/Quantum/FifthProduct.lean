import FormalResearch.Quantum.FifthOrder

/-!
# An exact nonnegative remainder for the order-five erasure bound

The three real trace moments multiply individually. The discrepancy
from the BEC formula is their covariance. Keeping the middle
summand gives strictness as soon as both inputs are non-flat.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def fifthGap (A B : Sq ι) (N E : Sq κ) :=
  (x A B-y A B)*(x N E-y N E) +
  (x A B-z A B)*(x N E-z N E) +
  (y A B-z A B)*(y N E-z N E)

theorem five_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    3*five (A ⊗ₖ N) (B ⊗ₖ E) - five A B * five N E = fifthGap A B N E := by
  rw [five_tensor ha hb]
  unfold five fifthGap
  ring

structure FifthSorted (A B : Sq ι) : Prop where
  xy : y A B ≤ x A B
  yz : z A B ≤ y A B
  nn : 0 ≤ z A B

theorem FifthSorted.nonneg (s : FifthSorted A B) : 0 ≤ five A B := by
  unfold five
  linarith [s.xy,s.yz,s.nn]

theorem FifthSorted.gap_lower (s : FifthSorted A B) (t : FifthSorted N E) :
    (x A B-z A B)*(x N E-z N E) ≤ fifthGap A B N E := by
  have a := mul_nonneg (sub_nonneg.mpr s.xy) (sub_nonneg.mpr t.xy)
  have b := mul_nonneg (sub_nonneg.mpr s.yz) (sub_nonneg.mpr t.yz)
  unfold fifthGap
  linarith

theorem FifthSorted.gap_nonnegative (s : FifthSorted A B) (t : FifthSorted N E) : 0 ≤ fifthGap A B N E :=
  le_trans (mul_nonneg (sub_nonneg.mpr (s.yz.trans s.xy))
    (sub_nonneg.mpr (t.yz.trans t.xy))) (s.gap_lower t)

def FifthFlat (A B : Sq ι) := x A B = z A B

theorem FifthSorted.gap_zero (s : FifthSorted A B) (t : FifthSorted N E) :
    fifthGap A B N E = 0 ↔ FifthFlat A B ∨ FifthFlat N E := by
  constructor
  · intro h
    by_contra! ne
    have a := lt_of_le_of_ne (s.yz.trans s.xy) (Ne.symm ne.1)
    have b := lt_of_le_of_ne (t.yz.trans t.xy) (Ne.symm ne.2)
    exact (lt_of_lt_of_le (mul_pos (sub_pos.mpr a)
      (sub_pos.mpr b)) (s.gap_lower t)).ne' h
  rintro (a|a)
  · have e := le_antisymm s.xy (a ▸ s.yz)
    simp [fifthGap,e,show x A B = z A B from a]
  · have e := le_antisymm t.xy (a ▸ t.yz)
    simp [fifthGap,e,show x N E = z N E from a]

end

theorem sorted_five (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    FifthSorted (total 5 P Q) (bias 5 P Q) := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 5 hp hq
  exact ⟨(xy_order a b).1,(yz_order a.isHermitian b c d).1,z_nonneg a b⟩

theorem k_five_leading (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    1/16 ≤ k 5 (cq P Q) := by
  rw [fifth_k hp hq tr]
  linarith [(sorted_five hp hq).nonneg]

def becFive (x y : ℝ) := (1/16-x)*(1/16-y)/(1-1/16)+1/16

theorem fifth_gap (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    k 5 (cq (xorZero P Q R S) (xorOne P Q R S)) -
      becFive (k 5 (cq P Q)) (k 5 (cq R S)) =
    fifthGap (total 5 P Q) (bias 5 P Q) (total 5 R S) (bias 5 R S) / (48/5) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  obtain ⟨e,f⟩ := coordinates_xor 5 hp hq hr hs
  obtain ⟨a,b,_⟩ := coordinate_psd 5 hp hq
  rw [fifth_k z o t,e,f,fifth_k hp hq tp,fifth_k hr hs tr,
    ← five_identity a.isHermitian b,becFive]
  ring

end FormalResearch.Quantum.Renyi
