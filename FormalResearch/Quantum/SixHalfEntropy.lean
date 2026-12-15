import FormalResearch.Quantum.SixHalfDual

/-!
# Sixth-order rigidity on the same entropy half

Endpoint cases, interior minimizers and the coexistence of two
distinct minimizing types at the shared corner are all explicit.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem eval_mid : evalH (sqrt 32) = log 2/2 := by
  have g := eval_dual mid_pos
  rw [mid_div] at g
  linarith

theorem eval_mid_eq {p : ℝ} (i : 0 < p) : evalH p = log 2/2 ↔ p = sqrt 32 := by
  rw [← eval_mid,eval_eq i mid_pos]

theorem half_iff {p : ℝ} (i : 0 < p) : evalH p ≤ log 2/2 ↔ sqrt 32 ≤ p := by
  rw [← eval_mid,eval_order i mid_pos]

theorem reverse_half_iff {p : ℝ} (i : 0 < p) : log 2/2 ≤ evalH p ↔ sqrt 32 ≤ 32/p := by
  rw [← half_iff (by positivity),eval_dual i]
  constructor <;> intro k <;> linarith

theorem low_half_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : entropy 6 (cq P Q) ≤ log 2/2) (j : entropy 6 (cq R S) ≤ log 2/2) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let low := bin (conv (inv H) (inv G))
    low ≤ output P Q R S ∧
      (output P Q R S = low ↔ H = 0 ∨ G = 0 ∨ ClassicalShape P Q ∧ ClassicalShape R S ∨
        H = log 2/2 ∧ G = log 2/2 ∧ DualShape P Q ∧ DualShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := h_pos (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)
  simp only [output,price_entropy] at i j ⊢
  rw [half_iff s.pos] at i
  rw [half_iff t.pos] at j
  rw [conv_inv a b c d,eval_order f e,eval_eq e f,eval_mid_eq s.pos,eval_mid_eq t.pos,← eval_thirtytwo,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨k.low_half s t i j,?_⟩
  rw [k.low_half_exact s t i j (endpoint_bound hp hq tp hr hs tr),
    original_balanced hp hq,original_balanced hr hs]
  rfl

theorem high_half_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : log 2/2 ≤ entropy 6 (cq P Q)) (j : log 2/2 ≤ entropy 6 (cq R S)) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let high := pscBound H G
    high ≤ output P Q R S ∧
      (output P Q R S = high ↔ H = log 2 ∨ G = log 2 ∨ DualShape P Q ∧ DualShape R S ∨
        H = log 2/2 ∧ G = log 2/2 ∧ ClassicalShape P Q ∧ ClassicalShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := psc_bound_pos a b c d
  simp only [output,price_entropy] at i j ⊢
  rw [reverse_half_iff s.pos] at i
  rw [reverse_half_iff t.pos] at j
  rw [psc_bound_eval a b c d,eval_order f e,eval_eq e f,eval_mid_eq s.pos,eval_mid_eq t.pos,← eval_one,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨k.high_half s t i j,?_⟩
  rw [k.high_half_exact s t i j (endpoint_bound hp hq tp hr hs tr),
    original_balanced hp hq,original_balanced hr hs]
  rfl

end FormalResearch.Quantum.Renyi.Lower.Six
