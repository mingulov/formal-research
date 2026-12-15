import FormalResearch.Quantum.SevenBalanced
import FormalResearch.Quantum.SevenFull

/-!
# All equality cases of order-seven HGT (V.15)

The endpoints are automatic. In the interior, only one pair of shapes minimizes off the seam. Exactly on the seam either pair works.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q : ℝ}

def ClassicalShape (P Q : Sq ι) := Balanced (P+Q) (P-Q) (pick (price P Q))

def DualShape (P Q : Sq ι) :=
  let A := total 7 P Q
  let B := bias 7 P Q
  Balanced (dualA A B (price P Q)) (dualB A B (price P Q)) (pick (64/price P Q))

theorem price_xor_pos (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    0 < price (xorZero P Q R S) (xorOne P Q R S) :=
  lt_of_lt_of_le zero_lt_one (triangle_certificate.bounds hp hq tp hr hs tr).2.2.1

theorem eval_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    evalH p = evalH q ↔ p = q := by
  constructor
  · intro l
    exact le_antisymm ((eval_order hq hp).mp l.ge) ((eval_order hp hq).mp l.le)
  · exact congrArg evalH

theorem psc_bound_eval (a : 1 ≤ p) (b : p ≤ 64) (c : 1 ≤ q) (d : q ≤ 64) :
    pscBound (evalH p) (evalH q) =
      evalH (p*q*h (pick (64/p)*pick (64/q))/64) := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have ap : 1 ≤ 64/p := (le_div_iff₀ hp).mpr (by linarith)
  have bp : 64/p ≤ 64 := (div_le_iff₀ hp).mpr (by linarith)
  have aq : 1 ≤ 64/q := (le_div_iff₀ hq).mpr (by linarith)
  have bq : 64/q ≤ 64 := (div_le_iff₀ hq).mpr (by linarith)
  have hn := h_pos (mul_nonneg (pick_spec ap bp).1 (pick_spec aq bq).1)
  rw [pscBound,← eval_dual hp,← eval_dual hq,conv_inv ap bp aq bq,
    ← eval_product hp hq,← eval_mul (mul_pos hp hq) hn]

theorem psc_bound_pos (a : 1 ≤ p) (b : p ≤ 64) (c : 1 ≤ q) (d : q ≤ 64) :
    0 < p*q*h (pick (64/p)*pick (64/q))/64 := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hn := h_pos (mul_nonneg (dual_parameters a b).y0 (dual_parameters c d).y0)
  positivity

theorem direct_cut (a : 0 < p) (b : 0 < q) :
    evalH p + evalH q ≤ log 2 ↔ 64 ≤ p*q := by
  rw [← eval_order (mul_pos a b) (by norm_num),eval_product a b,eval_sixtyfour]
  constructor <;> intro k <;> linarith

theorem reverse_cut (a : 0 < p) (b : 0 < q) :
    log 2 ≤ evalH p + evalH q ↔ p*q ≤ 64 := by
  rw [← eval_order (by norm_num) (mul_pos a b),eval_product a b,eval_sixtyfour]
  constructor <;> intro k <;> linarith

theorem seam_cut (a : 0 < p) (b : 0 < q) :
    evalH p + evalH q = log 2 ↔ p*q = 64 := by
  rw [← eval_eq (mul_pos a b) (by norm_num),eval_product a b,eval_sixtyfour]
  constructor <;> intro k <;> linarith

theorem direct_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : entropy 7 (cq P Q) + entropy 7 (cq R S) ≤ log 2) :
    let H := entropy 7 (cq P Q)
    let G := entropy 7 (cq R S)
    let low := bin (conv (inv H) (inv G))
    low ≤ output P Q R S ∧
      (output P Q R S = low ↔ H = 0 ∨ G = 0 ∨ ClassicalShape P Q ∧ ClassicalShape R S ∨
        H+G = log 2 ∧ DualShape P Q ∧ DualShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := h_pos (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)
  simp only [output,price_entropy] at i ⊢
  rw [direct_cut s.pos t.pos] at i
  rw [conv_inv a b c d,eval_order f e,eval_eq e f,seam_cut s.pos t.pos,← eval_sixtyfour,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨triangle_certificate.direct s t k i,?_⟩
  rw [k.direct_iff s t i,Twin,Twin,s.balanced_iff,t.balanced_iff,
    s.dual.balanced_iff,t.dual.balanced_iff,
    original_balanced hp hq,original_balanced hr hs]
  rfl

theorem reverse_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : log 2 ≤ entropy 7 (cq P Q) + entropy 7 (cq R S)) :
    let H := entropy 7 (cq P Q)
    let G := entropy 7 (cq R S)
    let high := pscBound H G
    high ≤ output P Q R S ∧
      (output P Q R S = high ↔ H = log 2 ∨ G = log 2 ∨ DualShape P Q ∧ DualShape R S ∨
        H+G = log 2 ∧ ClassicalShape P Q ∧ ClassicalShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := psc_bound_pos a b c d
  simp only [output,price_entropy] at i ⊢
  rw [reverse_cut s.pos t.pos] at i
  rw [psc_bound_eval a b c d,eval_order f e,eval_eq e f,seam_cut s.pos t.pos,← eval_one,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨triangle_certificate.reverse s t k i,?_⟩
  rw [k.reverse_iff s t i,Twin,Twin,s.balanced_iff,t.balanced_iff,
    s.dual.balanced_iff,t.dual.balanced_iff,
    original_balanced hp hq,original_balanced hr hs]
  rfl

end FormalResearch.Quantum.Renyi.Lower.Seven
