import FormalResearch.Quantum.SixthProduct

/-!
# The order-six BEC upper bound for independent binary CQ inputs

Hirche–Guan–Tomamichel (2305.02589), V.6 at m=6. In (V.16),
the final delta is inside the logarithm, as in the bracketed
order-two formula (V.13). Here delta = 1/32 and K = exp(-5H).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem bec_six_positive {x y : ℝ} (hx : 1/32 ≤ x) (hy : 1/32 ≤ y) :
    0 < becSix x y := by
  have a := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr hy)
  exact add_pos_of_nonneg_of_pos (div_nonneg a (by norm_num)) (by norm_num)

theorem log_six (a b z : ℝ) (ha : 1/32 ≤ a) (hb : 1/32 ≤ b) (hz : 0 < z) :
    (log z / (1-(6:ℝ)) ≤ bec 6 a b ↔ 0 ≤ z - becSix a b) ∧
    (log z / (1-(6:ℝ)) = bec 6 a b ↔ z - becSix a b = 0) := by
  have pos := bec_six_positive ha hb
  have e : bec 6 a b = log (becSix a b) / (1-(6:ℝ)) := by
    norm_num [bec,becSix]
  rw [e,sub_nonneg,sub_eq_zero,← Real.log_le_log_iff pos hz,
    eq_comm (a := z),le_antisymm_iff (a := becSix a b),← Real.log_le_log_iff pos hz,
    ← Real.log_le_log_iff hz pos]
  norm_num [div_neg]
  constructor <;> constructor <;> intro h
  · linarith
  · linarith
  · constructor <;> linarith
  · linarith [h.1,h.2]

theorem binary_xor_six (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let T := cq (xorZero P Q R S) (xorOne P Q R S)
    let upper := bec 6 (scalar 6 (cq P Q)) (scalar 6 (cq R S))
    T.PosSemidef ∧ T.trace = 1 ∧ entropy 6 T ≤ upper ∧
      (entropy 6 T = upper ↔
        spanSix (total 6 P Q) (bias 6 P Q) = 0 ∨ spanSix (total 6 R S) (bias 6 R S) = 0) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have x := k_six_leading hp hq tp
  have y := k_six_leading hr hs tr
  have low : (0:ℝ) < 1/32 := by norm_num
  have pos := low.trans_le (k_six_leading z o t)
  obtain ⟨le,eq⟩ := log_six _ _ _ x y pos
  have identity := sixth_gap hp hq tp hr hs tr
  rw [identity] at le eq
  have a := cone_six hp hq
  have b := cone_six hr hs
  refine ⟨cq_pos z o,(cq_trace _ _).trans t,?_⟩
  rw [scalar_eq 6 (by decide) _ (low.trans_le x),scalar_eq 6 (by decide) _ (low.trans_le y)]
  refine ⟨le.mpr (div_nonneg (a.sixGap_nonneg b) (by norm_num)),eq.trans ?_⟩
  rw [div_eq_zero_iff,or_iff_left (by norm_num : (24800:ℝ) ≠ 0),a.sixGap_zero b]

/-- Literal (V.3) equal priors, then parity with independent inputs.
The identity on the bit is implemented in k by the repeated block. -/
theorem hgt_V6_six
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let a := exp (-5 * entropy 6 (cq p q))
    let b := exp (-5 * entropy 6 (cq r s))
    entropy 6 (cq (xorZero p q r s) (xorOne p q r s)) ≤
      -(1/5) * log ((1/32-a)*(1/32-b)/(1-1/32)+1/32) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have e := (binary_xor_six (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts)).2.2.1
  dsimp only
  convert! e using 1
  norm_num [bec,scalar]
  ring

theorem sixth_flat_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    spanSix (total 6 P Q) (bias 6 P Q) = 0 ↔ ErasureExperiment P Q := by
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  refine ⟨fun h => to_original (by decide : 0 < 6) hp hq
    ((cone_six hp hq).rigid a.isHermitian b h),fun h => ?_⟩
  exact cubic_span (rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent 6))

theorem erasure_six_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S)) =
      bec 6 (scalar 6 (cq P Q)) (scalar 6 (cq R S)) ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  rw [← sixth_flat_iff hp hq,← sixth_flat_iff hr hs]
  exact (binary_xor_six hp hq tp hr hs tr).2.2.2

end FormalResearch.Quantum.Renyi
