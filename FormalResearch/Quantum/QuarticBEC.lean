import FormalResearch.Quantum.QuarticProduct

/-!
# The order-four BEC upper bound for independent binary CQ inputs

Hirche–Guan–Tomamichel (2305.02589), V.6 at m=4. In (V.16),
the final delta is inside the logarithm, as in the bracketed
order-two formula (V.13). Here delta = 1/8 and K = exp(-3H).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem bec_positive {x y : ℝ} (hx : 1/8 ≤ x) (hy : 1/8 ≤ y) :
    0 < becFour x y := by
  have a := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr hy)
  exact add_pos_of_nonneg_of_pos (div_nonneg a (by norm_num)) (by norm_num)

theorem log_four (a b z : ℝ) (ha : 1/8 ≤ a) (hb : 1/8 ≤ b) (hz : 0 < z) :
    (log z / (1-(4:ℝ)) ≤ bec 4 a b ↔ 0 ≤ z - becFour a b) ∧
    (log z / (1-(4:ℝ)) = bec 4 a b ↔ z - becFour a b = 0) := by
  have pos := bec_positive ha hb
  have e : bec 4 a b = log (becFour a b) / (1-(4:ℝ)) := by
    norm_num [bec,becFour]
  rw [e,sub_nonneg,sub_eq_zero,← Real.log_le_log_iff pos hz,
    eq_comm (a := z),le_antisymm_iff (a := becFour a b),← Real.log_le_log_iff pos hz,
    ← Real.log_le_log_iff hz pos]
  norm_num [div_neg]
  constructor <;> constructor <;> intro h
  · linarith
  · linarith
  · constructor <;> linarith
  · linarith [h.1,h.2]

theorem binary_xor_four (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let T := cq (xorZero P Q R S) (xorOne P Q R S)
    let upper := bec 4 (scalar 4 (cq P Q)) (scalar 4 (cq R S))
    T.PosSemidef ∧ T.trace = 1 ∧ entropy 4 T ≤ upper ∧
      (entropy 4 T = upper ↔
        Flat (total 4 P Q) (bias 4 P Q) ∨ Flat (total 4 R S) (bias 4 R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have x := k_four_leading hp hq tp
  have y := k_four_leading hr hs tr
  have low : (0:ℝ) < 1/8 := by norm_num
  have pos := low.trans_le (k_four_leading z o t)
  obtain ⟨le,eq⟩ := log_four _ _ _ x y pos
  have identity := quartic_gap hp hq tp hr hs tr
  rw [identity] at le eq
  have a := sorted_four hp hq
  have b := sorted_four hr hs
  refine ⟨cq_pos z o,(cq_trace _ _).trans t,?_⟩
  rw [scalar_eq 4 (by decide) _ (low.trans_le x),scalar_eq 4 (by decide) _ (low.trans_le y)]
  refine ⟨le.mpr (div_nonneg (a.gap_nonnegative b) (by norm_num)),eq.trans ?_⟩
  rw [div_eq_zero_iff,or_iff_left (by norm_num : (56:ℝ) ≠ 0),a.gap_zero b]

omit [DecidableEq ι] in
theorem fair_trace {X Y : Sq ι} (tx : X.trace = 1) (ty : Y.trace = 1) :
    ((1/2:ℝ) • X + (1/2:ℝ) • Y).trace = 1 := by
  rw [trace_add,trace_smul,trace_smul,tx,ty,← add_smul]
  norm_num

/-- Literal (V.3) equal priors, then parity with independent inputs.
The identity on the bit is implemented in k by the repeated block. -/
theorem hgt_V6_four
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let a := exp (-3 * entropy 4 (cq p q))
    let b := exp (-3 * entropy 4 (cq r s))
    entropy 4 (cq (xorZero p q r s) (xorOne p q r s)) ≤
      -(1/3) * log ((1/8-a)*(1/8-b)/(1-1/8)+1/8) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have e := (binary_xor_four (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts)).2.2.1
  dsimp only
  convert! e using 1
  norm_num [bec,scalar]
  ring

end FormalResearch.Quantum.Renyi
