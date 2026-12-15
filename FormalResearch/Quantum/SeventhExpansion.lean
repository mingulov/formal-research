import FormalResearch.Quantum.SeventhTensor

/-!
# A cubic split for the seventh-order power

Organize the trace into four 4×4 sums, instead of expanding the
full noncommutative binomial twice. At the end take the real part
of the chiral pair.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

def evenCube (A B : Sq ι) := A*A*A + A*B*B + B*A*B + B*B*A
def oddCube (A B : Sq ι) := A*A*B + A*B*A + B*A*A + B*B*B

set_option maxHeartbeats 850000 in
theorem seven_pap (A B : Sq ι) :
    (evenCube A B*A*evenCube A B).trace.re =
      (A*A*A*A*A*A*A).trace.re + 4*sA A B + 2*sB A B + sD A B + sE A B + 3*sF A B + 3*sG A B + sR A B := by
  simp only [evenCube,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,trace_add,
    Complex.add_re,rotate_aaaabba,rotate_abbaaaa,rotate_abbaabb,
    rotate_abbabab,rotate_abbabba,rotate_babaaaa,rotate_babaabb,
    rotate_bababab,rotate_bababba,rotate_bbaaaaa,rotate_bbaaabb,
    rotate_bbaabab,rotate_bbaabba,sA,sB,sD,sE,sF,sG,sR]
  ring

set_option maxHeartbeats 850000 in
theorem seven_pbq (A B : Sq ι) :
    (evenCube A B*B*oddCube A B).trace.re =
      sA A B + sB A B + sC A B + 2*sD A B + 2*sE A B + 2*sF A B + 2*sG A B + 3*sH A B + 2*sR A B := by
  simp only [evenCube,oddCube,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,
    trace_add,Complex.add_re,rotate_aaababa,rotate_aaabbaa,rotate_abbbaab,
    rotate_abbbaba,rotate_abbbbaa,rotate_babbaab,rotate_babbaba,
    rotate_babbbaa,rotate_babbbbb,rotate_bbabaab,rotate_bbababa,
    rotate_bbabbaa,rotate_bbabbbb,sA,sB,sC,sD,sE,sF,sG,sH,sR]
  ring

set_option maxHeartbeats 850000 in
theorem seven_qbp (A B : Sq ι) :
    (oddCube A B*B*evenCube A B).trace.re =
      sA A B + sB A B + sC A B + 2*sD A B + 2*sE A B + 2*sF A B + 2*sG A B + 3*sH A B + 2*sR A B := by
  simp only [oddCube,evenCube,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,
    trace_add,Complex.add_re,rotate_aabbaaa,rotate_aabbbba,rotate_ababaaa,
    rotate_ababbab,rotate_ababbba,rotate_baabaaa,rotate_baababb,
    rotate_baabbab,rotate_baabbba,rotate_bbbbaaa,rotate_bbbbabb,
    rotate_bbbbbab,rotate_bbbbbba,sA,sB,sC,sD,sE,sF,sG,sH,sR]
  ring

set_option maxHeartbeats 850000 in
theorem seven_qaq (A B : Sq ι) :
    (oddCube A B*A*oddCube A B).trace.re =
      sA A B + 3*sB A B + 5*sC A B + 2*sD A B + 2*sE A B + sH A B + 2*sR A B := by
  simp only [oddCube,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,trace_add,
    Complex.add_re,rotate_aabaaab,rotate_aabaaba,rotate_aababaa,
    rotate_abaaaab,rotate_abaaaba,rotate_abaabaa,rotate_abaabbb,
    rotate_baaaaab,rotate_baaaaba,rotate_baaabaa,rotate_baaabbb,
    rotate_bbbaaab,rotate_bbbaaba,rotate_bbbabaa,rotate_bbbabbb,sA,sB,sC,sD,
    sE,sH,sR]
  ring

theorem split_seven (P Q A B : Sq ι) :
    ((P+Q)*(A+B)*(P+Q)).trace.re + ((P-Q)*(A-B)*(P-Q)).trace.re =
      2*((P*A*P).trace.re+(P*B*Q).trace.re+(Q*B*P).trace.re+(Q*A*Q).trace.re) := by
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,trace_add,
    trace_sub,Complex.add_re,Complex.sub_re]
  ring

end

theorem seventh_expand (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A+B)^7).trace.re + ((A-B)^7).trace.re =
      2*((A^7).trace.re + 7*seven A B) := by
  have p : (A+B)^3 = evenCube A B + oddCube A B := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,evenCube,oddCube,Matrix.add_mul,Matrix.mul_add]
    abel
  have q : (A-B)^3 = evenCube A B - oddCube A B := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,evenCube,oddCube,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have e (T : Sq ι) : T^7 = T^3*T*T^3 := by rw [← pow_succ,← pow_add]
  rw [e (A+B),e (A-B),p,q,split_seven,seven_pap,seven_pbq,seven_qbp,seven_qaq,
    reverse_re ha hb]
  simp only [pow_succ,pow_zero,Matrix.one_mul,seven]
  ring

theorem seventh_k (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    k 7 (cq P Q) = (1 + 7*seven (total 7 P Q) (bias 7 P Q))/64 := by
  have a := k_coordinates 7 P Q
  obtain ⟨p,q,_⟩ := coordinate_psd 7 hp hq
  rw [seventh_expand p.isHermitian q,total_norm 7 (by decide) hp hq tr] at a
  linarith

end FormalResearch.Quantum.Renyi
