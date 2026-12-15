import FormalResearch.Quantum.SixSquareDual

/-!
# The two unrestricted entropy inequalities and their rigidity

All finite dimensions and priors are allowed. The shape for a
nonendpoint minimizer is classical on the low square and reflected
on the high square. Entropies are in nats.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem price_xor_pos (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    0 < price (xorZero P Q R S) (xorOne P Q R S) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have t : (xorZero P Q R S+xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tp,tr,one_mul]
  exact (side z o t).pos

theorem low_square_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : entropy 6 (cq P Q) ≤ ceiling) (j : entropy 6 (cq R S) ≤ ceiling) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let low := bin (conv (inv H) (inv G))
    low ≤ output P Q R S ∧
      (output P Q R S = low ↔ H = 0 ∨ G = 0 ∨ ClassicalShape P Q ∧ ClassicalShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := h_pos (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)
  simp only [output,price_entropy] at i j ⊢
  rw [ceiling_iff s.pos] at i
  rw [ceiling_iff t.pos] at j
  rw [conv_inv a b c d,eval_order f e,eval_eq e f,← eval_thirtytwo,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  refine ⟨k.low_square s t i j,?_⟩
  rw [k.low_exact s t i j (endpoint_bound hp hq tp hr hs tr),
    original_balanced hp hq,original_balanced hr hs]
  rfl

theorem high_square_sharp (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (i : log 2-ceiling ≤ entropy 6 (cq P Q)) (j : log 2-ceiling ≤ entropy 6 (cq R S)) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let high := pscBound H G
    high ≤ output P Q R S ∧
      (output P Q R S = high ↔ H = log 2 ∨ G = log 2 ∨ DualShape P Q ∧ DualShape R S) := by
  have s := side hp hq tp
  have t := side hr hs tr
  have k := joint hp hq tp hr hs tr
  obtain ⟨a,b⟩ := s.range
  obtain ⟨c,d⟩ := t.range
  have e := price_xor_pos hp hq tp hr hs tr
  have f := psc_bound_pos a b c d
  simp only [output,price_entropy] at i j ⊢
  rw [reflected_ceiling_iff s.pos] at i
  rw [reflected_ceiling_iff t.pos] at j
  rw [psc_bound_eval a b c d,eval_order f e,eval_eq e f,← eval_one,
    eval_eq s.pos (by norm_num),eval_eq t.pos (by norm_num)]
  exact ⟨k.high_square s t i j,k.high_exact s t i j (endpoint_bound hp hq tp hr hs tr)⟩

end FormalResearch.Quantum.Renyi.Lower.Six
