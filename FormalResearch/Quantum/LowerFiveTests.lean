import FormalResearch.Quantum.LowerFiveBalanced

/-!
# Matrix rigidity in the order-five lower bound

A pair of Hilbert-space tests characterizes the two nontrivial
families. The first is on the original blocks and the second is on
their doubled, support-normalized coordinates.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def ClassicalShape (P Q : Sq ι) := Balanced (P+Q) (P-Q) (pick (price P Q))

def DualShape (P Q : Sq ι) :=
  let A := total 5 P Q
  let B := bias 5 P Q
  Balanced (cq (A+B) (A-B)) (off (CFC.sqrt (A+B)) (CFC.sqrt (A-B))) (pick (16/price P Q))

theorem total_w (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    ((total 5 P Q)^5).trace.re = 1 := total_norm 5 (by decide) hp hq tp

theorem classical_shape (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Symmetric (price P Q) (spread P Q) (residue P Q) ↔ ClassicalShape P Q := by
  have v := price_feasible hp hq tp
  obtain ⟨a,b,c,d⟩ := coordinate_psd 5 hp hq
  rw [ClassicalShape,← original_balanced hp hq]
  refine sym_balanced a b c d ?_ ?_ ?_ ?_ (pick_spec v.low v.high).2.2 <;>
    rw [total_w hp hq tp]
  · norm_num
  · rw [one_mul,price_eq hp hq tp]
  · rw [one_mul,spread]
  · rw [one_mul,residue]

theorem dual_shape (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Pure (price P Q) (spread P Q) (residue P Q) ↔ DualShape P Q := by
  let A := total 5 P Q
  let B := bias 5 P Q
  let U := CFC.sqrt (A+B)
  let V := CFC.sqrt (A-B)
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  obtain ⟨_,_,c,d⟩ := coordinate_psd 5 hp hq
  have r : U*U = A+B := CFC.sqrt_mul_sqrt_self _ c.nonneg
  have s : V*V = A-B := CFC.sqrt_mul_sqrt_self _ d.nonneg
  have feas := price_feasible hp hq tp
  have h : 0 < price P Q := by linarith [feas.low]
  have hw : (A^5).trace.re = 1 := total_w hp hq tp
  have he : price P Q = 1+5*five A B := price_eq hp hq tp
  have wh : ((cq (A+B) (A-B))^5).trace.re = 2*price P Q := by
    rw [dual_h,fifth_expand,hw,he]
  have uh := dual_x r s
  have vh := dual_y r s
  have bh := dual_z r s
  rw [expand_dual_x,hw] at uh
  rw [expand_dual_y,hw] at vh
  rw [expand_dual_z,hw] at bh
  obtain ⟨l,m⟩ := dual_signs a.isHermitian b.isHermitian r s
  rw [← sym_dual h]
  refine sym_balanced (cq_pos c d) (off_hermitian a.isHermitian b.isHermitian) l m
    ?_ ?_ ?_ ?_ (pick_spec feas.dual.low feas.dual.high).2.2
  · rw [wh]; positivity
  · rw [wh,five,uh,vh,bh]
    field_simp
    unfold five at he
    linarith
  · change ((cq (A+B) (A-B))^5).trace.re*(4*(y A B-z A B)/price P Q) =
      x (cq (A+B) (A-B)) (off U V)-y (cq (A+B) (A-B)) (off U V)
    rw [wh,uh,vh]
    field_simp
    ring
  · change ((cq (A+B) (A-B))^5).trace.re*(4*(x A B-y A B)/price P Q) =
      y (cq (A+B) (A-B)) (off U V)-z (cq (A+B) (A-B)) (off U V)
    rw [wh,vh,bh]
    field_simp
    ring

theorem edge_entropy (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Edge (price P Q) ↔ entropy 5 (cq P Q) = 0 ∨ entropy 5 (cq P Q) = log 2 := by
  have a := (price_feasible hp hq tp).low
  have h : 0 < price P Q := by linarith
  rw [price_entropy,← eval_one,← eval_sixteen,eval_eq h (by norm_num),eval_eq h (by norm_num)]
  exact or_comm

theorem matrix_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let H := entropy 5 (cq P Q)
    let G := entropy 5 (cq R S)
    let Z := entropy 5 (cq (xorZero P Q R S) (xorOne P Q R S))
    Exact H G Z ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ ClassicalShape P Q ∧ ClassicalShape R S) ∨
      (log 2 ≤ H+G ∧ DualShape P Q ∧ DualShape R S) := by
  have hp₀ : 0 < price P Q := by linarith [(price_feasible hp hq tp).low]
  have hq₀ : 0 < price R S := by linarith [(price_feasible hr hs tr).low]
  have a : entropy 5 (cq P Q) + entropy 5 (cq R S) ≤ log 2 ↔ 16 ≤ price P Q*price R S := by
    rw [price_entropy,price_entropy,← eval_mul hp₀ hq₀,← eval_one,
      eval_order (by positivity) (by norm_num)]
    constructor <;> intro t <;> linarith
  have b : log 2 ≤ entropy 5 (cq P Q) + entropy 5 (cq R S) ↔ price P Q*price R S ≤ 16 := by
    rw [price_entropy,price_entropy,← eval_mul hp₀ hq₀,← eval_one,
      eval_order (by norm_num) (by positivity)]
    constructor <;> intro t <;> linarith
  dsimp only
  rw [exact_iff hp hq tp hr hs tr,Optimal,edge_entropy hp hq tp,edge_entropy hr hs tr,
    classical_shape hp hq tp,classical_shape hr hs tr,dual_shape hp hq tp,dual_shape hr hs tr,a,b]

end FormalResearch.Quantum.Renyi.Lower.Five
