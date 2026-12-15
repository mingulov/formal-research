import FormalResearch.Quantum.SixCenterIdentity

/-!
# The midpoint certificate is nonnegative

The positive multiplier is retained at the root and cancelled
only at the end.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Near.bound {l : Offset} {W z : ℝ} (s : Near l W z) (w : 0 ≤ W)
    (p : l.Positive) (m : Middle z) : 0 ≤ radius l W z := by
  apply nonneg_of_mul_nonneg_right _ m.midScale_pos
  rw [← show central l W z = midScale z * radius l W z by
    rw [central_identity,m.eq,sub_self,zero_mul,add_zero]]
  unfold central
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ((mul_nonneg (mul_nonneg m.midL0_pos.le w) s.g6))
    (mul_nonneg (mul_nonneg m.midL1_pos.le p.a) s.d0))
    (mul_nonneg (mul_nonneg m.midL2_pos.le p.a) s.d2))
    (mul_nonneg (mul_nonneg m.midL3_pos.le p.a) s.mix))
    (mul_nonneg (mul_nonneg m.midL4_pos.le p.b) p.e))
    (mul_nonneg (mul_nonneg m.midL5_pos.le p.b) s.d2))
    (mul_nonneg (mul_nonneg m.midL6_pos.le p.b) s.db))
    (mul_nonneg (mul_nonneg m.midL7_pos.le p.b) s.mix))
    (mul_nonneg (mul_nonneg m.midL8_pos.le p.c) p.e))
    (mul_nonneg (mul_nonneg m.midL9_pos.le p.c) s.d0))
    (mul_nonneg (mul_nonneg m.midL10_pos.le p.c) s.d2))
    (mul_nonneg (mul_nonneg m.midL11_pos.le p.c) s.db))
    (mul_nonneg (mul_nonneg m.midL12_pos.le p.d) s.g5))
    (mul_nonneg (mul_nonneg m.midL13_pos.le p.d) s.g6))
    (mul_nonneg (mul_nonneg m.midL14_pos.le p.d) s.d0))
    (mul_nonneg (mul_nonneg m.midL15_pos.le p.d) s.db))
    (mul_nonneg (mul_nonneg m.midL16_pos.le p.e) s.g6))
    (mul_nonneg (mul_nonneg m.midL17_pos.le p.e) s.mix))
    (mul_nonneg (mul_nonneg m.midL18_pos.le p.f) s.g6))
    (mul_nonneg (mul_nonneg m.midL19_pos.le p.f) s.d2))
    (mul_nonneg (mul_nonneg m.midL20_pos.le p.f) s.mix))
    (mul_nonneg (mul_nonneg m.midL21_pos.le s.g5) s.g6))
    (mul_nonneg (mul_nonneg m.midL22_pos.le s.g5) s.a1))
    (mul_nonneg (mul_nonneg m.midL23_pos.le s.g6) s.d2))
    (mul_nonneg (mul_nonneg m.midL24_pos.le s.g6) s.db))
    (mul_nonneg (mul_nonneg m.midL25_pos.le s.a1) s.mix)

end FormalResearch.Quantum.Renyi.Lower.Six
