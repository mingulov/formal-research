import FormalResearch.Quantum.LowerSixEntropy
import FormalResearch.Quantum.LowerSixBounds
import FormalResearch.Quantum.LowerHGT

/-!
# Hirche–Guan–Tomamichel V.5 at order six with a commuting input

The two inclusive branches are stated in terms of actual CQ
entropy, the order-five binary entropy, its small-argument inverse
and the standard binary convolution. No optimality assumption enters.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def Statement (H G Z : ℝ) :=
  (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
  (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z)

theorem Bounds.entropy_form {p q r : ℝ} (s : Bounds p q r) :
    Statement (evalH p) (evalH q) (evalH r) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,u,v⟩ := s
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have h₁ : 0 < p*q/32 := by positivity
  have h₂ : (0:ℝ) < 1 := by norm_num
  constructor
  · intro l
    rw [← eval_mul hp hq,← eval_one,eval_order h₁ h₂] at l
    rw [conv_inv a b c d,eval_order (h_pos
      (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)) hr]
    exact u (by linarith)
  · intro l
    rw [← eval_mul hp hq,← eval_one,eval_order h₂ h₁] at l
    have ap : 1 ≤ 32/p := (le_div_iff₀ hp).mpr (by linarith)
    have bp : 32/p ≤ 32 := (div_le_iff₀ hp).mpr (by linarith)
    have aq : 1 ≤ 32/q := (le_div_iff₀ hq).mpr (by linarith)
    have bq : 32/q ≤ 32 := (div_le_iff₀ hq).mpr (by linarith)
    have hn := h_pos (mul_nonneg (pick_spec ap bp).1 (pick_spec aq bq).1)
    rw [← eval_dual hp,← eval_dual hq,conv_inv ap bp aq bq,
      ← eval_product hp hq,← eval_mul (mul_pos hp hq) hn,eval_order (by positivity) hr]
    exact v (by linarith)

theorem price_entropy (P Q : Sq ι) : entropy 6 (cq P Q) = evalH (price P Q) := by
  unfold entropy evalH price
  norm_num

theorem input_range (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    0 ≤ entropy 6 (cq P Q) ∧ entropy 6 (cq P Q) ≤ log 2 := by
  have e := price_range hp hq tp
  have h : 0 < price P Q := by linarith [e.1]
  rw [price_entropy]
  constructor
  · rw [← eval_thirtytwo,eval_order (by norm_num) h]
    exact e.2
  · rw [← eval_one,eval_order h (by norm_num)]
    exact e.1

theorem arbitrary_priors (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S))
      (entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  simp only [price_entropy]
  exact (mixed_bounds hp hq tp hr hs tr comm).entropy_form

/-- The direct branch is valid even above the threshold in this class. -/
theorem direct_entropy (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    bin (conv (inv (entropy 6 (cq P Q))) (inv (entropy 6 (cq R S)))) ≤
      entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S)) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,_⟩ := mixed_bounds hp hq tp hr hs tr comm
  simp only [price_entropy]
  rw [conv_inv a b c d,eval_order (h_pos
    (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)) (by linarith)]
  exact direct_price hp hq tp hr hs tr comm

/-- Literal (V.15), specialized to order six with a commuting input, starting at (V.3).
The XOR state has the two independent tensor-product sums as its blocks. -/
theorem hgt_V5_six_mixed
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := entropy 6 (cq p q)
    let G := entropy 6 (cq r s)
    let Z := entropy 6 (cq (xorZero p q r s) (xorOne p q r s))
    (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
    (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  exact arbitrary_priors (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts) (comm.imp (fun e => (e.smul_left _).smul_right _)
      (fun e => (e.smul_left _).smul_right _))

end FormalResearch.Quantum.Renyi.Lower.Six
