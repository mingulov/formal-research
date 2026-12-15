import FormalResearch.Quantum.FifthProduct

/-!
# The order-five BEC upper bound for independent binary CQ inputs

Hirche–Guan–Tomamichel (2305.02589), V.6 at m=5. In (V.16),
the final delta is inside the logarithm, as in the bracketed
order-two formula (V.13). Here delta = 1/16 and K = exp(-4H).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem bec_five_positive {x y : ℝ} (hx : 1/16 ≤ x) (hy : 1/16 ≤ y) :
    0 < becFive x y := by
  have a := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr hy)
  exact add_pos_of_nonneg_of_pos (div_nonneg a (by norm_num)) (by norm_num)

theorem log_five (a b z : ℝ) (ha : 1/16 ≤ a) (hb : 1/16 ≤ b) (hz : 0 < z) :
    (log z / (1-(5:ℝ)) ≤ bec 5 a b ↔ 0 ≤ z - becFive a b) ∧
    (log z / (1-(5:ℝ)) = bec 5 a b ↔ z - becFive a b = 0) := by
  have pos := bec_five_positive ha hb
  have e : bec 5 a b = log (becFive a b) / (1-(5:ℝ)) := by
    norm_num [bec,becFive]
  rw [e,sub_nonneg,sub_eq_zero,← Real.log_le_log_iff pos hz,
    eq_comm (a := z),le_antisymm_iff (a := becFive a b),← Real.log_le_log_iff pos hz,
    ← Real.log_le_log_iff hz pos]
  norm_num [div_neg]
  constructor <;> constructor <;> intro h
  · linarith
  · linarith
  · constructor <;> linarith
  · linarith [h.1,h.2]

theorem binary_xor_five (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let T := cq (xorZero P Q R S) (xorOne P Q R S)
    let upper := bec 5 (scalar 5 (cq P Q)) (scalar 5 (cq R S))
    T.PosSemidef ∧ T.trace = 1 ∧ entropy 5 T ≤ upper ∧
      (entropy 5 T = upper ↔
        FifthFlat (total 5 P Q) (bias 5 P Q) ∨ FifthFlat (total 5 R S) (bias 5 R S)) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  have x := k_five_leading hp hq tp
  have y := k_five_leading hr hs tr
  have low : (0:ℝ) < 1/16 := by norm_num
  have pos := low.trans_le (k_five_leading z o t)
  obtain ⟨le,eq⟩ := log_five _ _ _ x y pos
  have identity := fifth_gap hp hq tp hr hs tr
  rw [identity] at le eq
  have a := sorted_five hp hq
  have b := sorted_five hr hs
  refine ⟨cq_pos z o,(cq_trace _ _).trans t,?_⟩
  rw [scalar_eq 5 (by decide) _ (low.trans_le x),scalar_eq 5 (by decide) _ (low.trans_le y)]
  refine ⟨le.mpr (div_nonneg (a.gap_nonnegative b) (by norm_num)),eq.trans ?_⟩
  rw [div_eq_zero_iff,or_iff_left (by norm_num : (48/5:ℝ) ≠ 0),a.gap_zero b]

/-- Literal (V.3) equal priors, then parity with independent inputs.
The identity on the bit is implemented in k by the repeated block. -/
theorem hgt_V6_five
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let a := exp (-4 * entropy 5 (cq p q))
    let b := exp (-4 * entropy 5 (cq r s))
    entropy 5 (cq (xorZero p q r s) (xorOne p q r s)) ≤
      -(1/4) * log ((1/16-a)*(1/16-b)/(1-1/16)+1/16) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have e := (binary_xor_five (hp.smul h) (hq.smul h) (fair_trace tp tq)
    (hr.smul h) (hs.smul h) (fair_trace tr ts)).2.2.1
  dsimp only
  convert! e using 1
  norm_num [bec,scalar]
  ring

theorem fifth_flat_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    FifthFlat (total 5 P Q) (bias 5 P Q) ↔ ErasureExperiment P Q := by
  obtain ⟨a,b,c,d⟩ := coordinate_psd 5 hp hq
  constructor
  · intro h
    obtain ⟨p,p'⟩ := xy_order a b
    obtain ⟨q,q'⟩ := yz_order a.isHermitian b c d
    unfold FifthFlat at h
    exact to_original (by decide : 0 < 5) hp hq
      (cubic_of_zero (p' (by linarith)) (q' (by linarith)))
  intro h
  have hc : Cubic (total 5 P Q) (bias 5 P Q) :=
    rescale_cubic (split_cubic (erasure_experiment_iff.mp h)) (exponent 5)
  have f : ∀ A B : Sq ι, Cubic A B → FifthFlat A B := by
    intro A B he
    have eq : B*B*B*B = A*A*B*B := by
      simpa only [pow_succ,pow_zero,Matrix.one_mul] using congrArg (fun Z => Z*B) he.2
    rw [FifthFlat,x,z,Matrix.mul_assoc A B,Matrix.mul_assoc A (B*B),
      Matrix.mul_assoc A (B*B*B),eq]
    simp only [Matrix.mul_assoc]
  exact f _ _ hc

theorem erasure_five_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    entropy 5 (cq (xorZero P Q R S) (xorOne P Q R S)) =
      bec 5 (scalar 5 (cq P Q)) (scalar 5 (cq R S)) ↔
      ErasureExperiment P Q ∨ ErasureExperiment R S := by
  rw [← fifth_flat_iff hp hq,← fifth_flat_iff hr hs]
  exact (binary_xor_five hp hq tp hr hs tr).2.2.2

end FormalResearch.Quantum.Renyi
