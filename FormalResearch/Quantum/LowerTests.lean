import FormalResearch.Quantum.LowerBalanced

/-!
# Matrix rigidity in the order-four lower bound

A pair of Hilbert-space tests characterizes the two nontrivial
families. The first is on the original blocks and the second is on
their doubled, support-normalized coordinates.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def ClassicalShape (P Q : Sq ι) := Balanced (P+Q) (P-Q) (pick (price P Q))

def DualShape (P Q : Sq ι) :=
  let A := total 4 P Q
  let B := bias 4 P Q
  Balanced (cq (A+B) (A-B)) (off (CFC.sqrt (A+B)) (CFC.sqrt (A-B))) (pick (8/price P Q))

theorem total_w (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    w (total 4 P Q) = 1 := by
  simpa only [w,pow_succ,pow_zero,Matrix.one_mul] using total_norm 4 (by decide) hp hq tp

theorem classical_shape (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Symmetric (price P Q) (spread P Q) (residue P Q) ↔ ClassicalShape P Q := by
  have v := price_feasible hp hq tp
  obtain ⟨a,b,_,_⟩ := coordinate_psd 4 hp hq
  rw [ClassicalShape,← original_balanced hp hq]
  refine sym_balanced a.isHermitian b ?_ ?_ ?_ ?_ (pick_spec v.low v.high).2.2 <;>
    rw [total_w hp hq tp]
  · norm_num
  · rw [one_mul,price_eq hp hq tp]
  · rw [one_mul,spread]
  · rw [one_mul,residue]

theorem dual_shape (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Pure (price P Q) (spread P Q) (residue P Q) ↔ DualShape P Q := by
  let A := total 4 P Q
  let B := bias 4 P Q
  let U := CFC.sqrt (A+B)
  let V := CFC.sqrt (A-B)
  have a : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have b : V.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  obtain ⟨_,_,c,d⟩ := coordinate_psd 4 hp hq
  have r : U*U = A+B := CFC.sqrt_mul_sqrt_self _ c.nonneg
  have s : V*V = A-B := CFC.sqrt_mul_sqrt_self _ d.nonneg
  have feas := price_feasible hp hq tp
  have h : 0 < price P Q := by linarith [feas.low]
  have hw : w A = 1 := total_w hp hq tp
  have he : price P Q = 1+moment A B := price_eq hp hq tp
  have wh : w (cq (A+B) (A-B)) = 2*price P Q := by
    rw [dual_h,expand_dual_h,hw,he]
  have uh := dual_u r s
  have vh := dual_v r s
  have bh := dual_w r s
  rw [expand_dual_u,hw] at uh
  rw [expand_dual_v,hw] at vh
  rw [expand_dual_w,hw] at bh
  rw [← sym_dual h]
  refine sym_balanced (cq_pos c d).isHermitian (off_hermitian a.isHermitian b.isHermitian)
    ?_ ?_ ?_ ?_ (pick_spec feas.dual.low feas.dual.high).2.2
  · change 0 < w (cq (A+B) (A-B))
    rw [wh]; positivity
  · change w (cq (A+B) (A-B))*(8/price P Q) =
      w (cq (A+B) (A-B))+moment (cq (A+B) (A-B)) (off U V)
    rw [wh,moment,uh,vh,bh]
    field_simp
    unfold moment at he
    linarith
  · change w (cq (A+B) (A-B))*(2*(v A B-w B)/price P Q) =
      u (cq (A+B) (A-B)) (off U V)-v (cq (A+B) (A-B)) (off U V)
    rw [wh,uh,vh]
    field_simp
    ring
  · change w (cq (A+B) (A-B))*(4*(u A B-v A B)/price P Q) =
      v (cq (A+B) (A-B)) (off U V)-w (off U V)
    rw [wh,vh,bh]
    field_simp
    ring

theorem edge_entropy (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    Edge (price P Q) ↔ entropy 4 (cq P Q) = 0 ∨ entropy 4 (cq P Q) = log 2 := by
  have a := (price_feasible hp hq tp).low
  have h : 0 < price P Q := by linarith
  rw [price_entropy,← eval_one,← eval_eight,eval_eq h (by norm_num),eval_eq h (by norm_num)]
  exact or_comm

theorem matrix_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let H := entropy 4 (cq P Q)
    let G := entropy 4 (cq R S)
    let Z := entropy 4 (cq (xorZero P Q R S) (xorOne P Q R S))
    Exact H G Z ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ ClassicalShape P Q ∧ ClassicalShape R S) ∨
      (log 2 ≤ H+G ∧ DualShape P Q ∧ DualShape R S) := by
  have hp₀ : 0 < price P Q := by linarith [(price_feasible hp hq tp).low]
  have hq₀ : 0 < price R S := by linarith [(price_feasible hr hs tr).low]
  have a : entropy 4 (cq P Q) + entropy 4 (cq R S) ≤ log 2 ↔ 8 ≤ price P Q*price R S := by
    rw [price_entropy,price_entropy,← eval_mul hp₀ hq₀,← eval_one,
      eval_order (by positivity) (by norm_num)]
    constructor <;> intro t <;> linarith
  have b : log 2 ≤ entropy 4 (cq P Q) + entropy 4 (cq R S) ↔ price P Q*price R S ≤ 8 := by
    rw [price_entropy,price_entropy,← eval_mul hp₀ hq₀,← eval_one,
      eval_order (by norm_num) (by positivity)]
    constructor <;> intro t <;> linarith
  dsimp only
  rw [exact_iff hp hq tp hr hs tr,Optimal,edge_entropy hp hq tp,edge_entropy hr hs tr,
    classical_shape hp hq tp,classical_shape hr hs tr,dual_shape hp hq tp,dual_shape hr hs tr,a,b]

end FormalResearch.Quantum.Renyi.Lower
