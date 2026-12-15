import FormalResearch.Quantum.SeventhProduct

/-!
# The order-seven BEC upper bound for independent binary CQ inputs

Hirche–Guan–Tomamichel (2305.02589), V.6 at m=7. In (V.16),
the final delta is inside the logarithm, as in the bracketed
order-two formula (V.13). Here delta = 1/64 and K = exp(-6H).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem bec_seven_positive {x y : ℝ} (hx : 1/64 ≤ x) (hy : 1/64 ≤ y) :
    0 < becSeven x y := by
  have a := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr hy)
  exact add_pos_of_nonneg_of_pos (div_nonneg a (by norm_num)) (by norm_num)

theorem log_seven (a b z : ℝ) (ha : 1/64 ≤ a) (hb : 1/64 ≤ b) (hz : 0 < z) :
    (log z / (1-(7:ℝ)) ≤ bec 7 a b ↔ 0 ≤ z - becSeven a b) ∧
    (log z / (1-(7:ℝ)) = bec 7 a b ↔ z - becSeven a b = 0) := by
  have pos := bec_seven_positive ha hb
  have e : bec 7 a b = log (becSeven a b) / (1-(7:ℝ)) := by
    norm_num [bec,becSeven]
  rw [e,sub_nonneg,sub_eq_zero,← Real.log_le_log_iff pos hz,
    eq_comm (a := z),le_antisymm_iff (a := becSeven a b),← Real.log_le_log_iff pos hz,
    ← Real.log_le_log_iff hz pos]
  norm_num [div_neg]
  constructor <;> constructor <;> intro h
  · linarith
  · linarith
  · constructor <;> linarith
  · linarith [h.1,h.2]

theorem binary_xor_seven (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let T := cq (xorZero P Q R S) (xorOne P Q R S)
    let upper := bec 7 (scalar 7 (cq P Q)) (scalar 7 (cq R S))
    T.PosSemidef ∧ T.trace = 1 ∧ entropy 7 T ≤ upper ∧
      (entropy 7 T = upper ↔
        ErasureExperiment P Q ∨ ErasureExperiment R S) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have x := k_seven_leading hp hq tp
  have y := k_seven_leading hr hs tr
  have low : (0:ℝ) < 1/64 := by norm_num
  have pos := low.trans_le (k_seven_leading z o t)
  obtain ⟨le,eq⟩ := log_seven _ _ _ x y pos
  have identity := seventh_gap hp hq tp hr hs tr
  rw [identity] at le eq
  have a := cone_seven_branches hp hq
  have b := cone_seven_branches hr hs
  refine ⟨cq_pos z o,(cq_trace _ _).trans t,?_⟩
  rw [scalar_eq 7 (by decide) _ (low.trans_le x),scalar_eq 7 (by decide) _ (low.trans_le y)]
  refine ⟨le.mpr (div_nonneg (a.gap_nonneg b) (by norm_num)),eq.trans ?_⟩
  rw [div_eq_zero_iff,or_iff_left (by norm_num : (9216/7:ℝ) ≠ 0),seven_gap_iff hp hq hr hs]

/-- Literal (V.3) equal priors, then parity with independent inputs.
The identity on the bit is implemented in k by the repeated block. -/
theorem hgt_V6_seven
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let a := exp (-6 * entropy 7 (cq p q))
    let b := exp (-6 * entropy 7 (cq r s))
    entropy 7 (cq (xorZero p q r s) (xorOne p q r s)) ≤
      -(1/6) * log ((1/64-a)*(1/64-b)/(1-1/64)+1/64) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have e := (binary_xor_seven (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts)).2.2.1
  dsimp only
  convert! e using 1
  norm_num [bec,scalar]
  ring

theorem erasure_seven_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    entropy 7 (cq (xorZero P Q R S) (xorOne P Q R S)) =
      bec 7 (scalar 7 (cq P Q)) (scalar 7 (cq R S)) ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  exact (binary_xor_seven hp hq tp hr hs tr).2.2.2

end FormalResearch.Quantum.Renyi
