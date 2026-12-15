import FormalResearch.Quantum.SixFaces

/-!
# All equality cases of order-six HGT (V.15)

The endpoints are automatic. In the interior, only one pair of shapes minimizes off the seam. Exactly on the seam either pair works.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q : ℝ}

theorem direct_cut (a : 0 < p) (b : 0 < q) :
    evalH p + evalH q ≤ log 2 ↔ 32 ≤ p*q := by
  rw [← eval_order (mul_pos a b) (by norm_num),eval_product a b,eval_thirtytwo]
  constructor <;> intro k <;> linarith

theorem reverse_cut (a : 0 < p) (b : 0 < q) :
    log 2 ≤ evalH p + evalH q ↔ p*q ≤ 32 := by
  rw [← eval_order (by norm_num) (mul_pos a b),eval_product a b,eval_thirtytwo]
  constructor <;> intro k <;> linarith

theorem seam_cut (a : 0 < p) (b : 0 < q) :
    evalH p + evalH q = log 2 ↔ p*q = 32 := by
  rw [← eval_eq (mul_pos a b) (by norm_num),eval_product a b,eval_thirtytwo]
  constructor <;> intro k <;> linarith

theorem direct_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : entropy 6 (cq P Q) + entropy 6 (cq R S) ≤ log 2) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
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
  rw [conv_inv a b c d,eval_order f e,eval_eq e f,seam_cut s.pos t.pos,← eval_thirtytwo,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨triangle_certificate.direct s t k i,?_⟩
  rw [k.direct_iff s t i (endpoint_bound hp hq tp hr hs tr),
    original_balanced hp hq,original_balanced hr hs]
  rfl

theorem reverse_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : log 2 ≤ entropy 6 (cq P Q) + entropy 6 (cq R S)) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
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
  rw [k.reverse_iff s t i (endpoint_bound hp hq tp hr hs tr),
    original_balanced hp hq,original_balanced hr hs]
  rfl

end FormalResearch.Quantum.Renyi.Lower.Six
