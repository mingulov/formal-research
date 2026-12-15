import FormalResearch.Quantum.SixHalfEntropy

/-!
# HGT (V.15) at six: the same-half domain without class restrictions

Both the physical lower bound and a true minimum at prescribed
entropies. Fair qubit channels attain the minimum even when the
competitors have arbitrary priors and dimensions.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def SameHalf (H G : ℝ) :=
  (H ≤ log 2/2 ∧ G ≤ log 2/2) ∨
    (log 2/2 ≤ H ∧ log 2/2 ≤ G)

theorem same_half_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (square : SameHalf (entropy 6 (cq P Q)) (entropy 6 (cq R S))) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S)) (output P Q R S) := by
  rcases square with ⟨i,j⟩|⟨i,j⟩
  · have g := (low_half_sharp hp hq tp hr hs tr i j).1
    refine ⟨fun _ => g,fun k => ?_⟩
    change pscBound _ _ ≤ _
    rw [← seam (le_antisymm (by linarith) k)]
    exact g
  · have g := (high_half_sharp hp hq tp hr hs tr i j).1
    refine ⟨fun k => ?_,fun _ => g⟩
    rw [seam (le_antisymm k (by linarith))]
    exact g

/-- Literal fair-input specialization; no hypothesis on spectral type. -/
theorem hgt_V5_six_same_half
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := entropy 6 (cq p q)
    let G := entropy 6 (cq r s)
    let Z := entropy 6 (cq (xorZero p q r s) (xorOne p q r s))
    SameHalf H G →
    (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
    (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z) := by
  have g : (0:ℝ) ≤ 1/2 := by norm_num
  exact same_half_bound (hp.smul g) (hq.smul g) (fair_trace tp tq)
    (hr.smul g) (hs.smul g) (fair_trace tr ts)

theorem hgt_V5_six_same_half_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) (square : SameHalf H G) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      entropy 6 (cq (half P) (half Q)) = H ∧ entropy 6 (cq (half R) (half S)) = G ∧
      (H+G ≤ log 2 → output (half P) (half Q) (half R) (half S) = bin (conv (inv H) (inv G))) ∧
      (log 2 ≤ H+G → output (half P) (half Q) (half R) (half S) = pscBound H G) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        entropy 6 (cq A B) = H → entropy 6 (cq C D) = G →
        output (half P) (half Q) (half R) (half S) ≤ output A B C D := by
  obtain ⟨P,Q,R,S,u,v,_,i,j,m,n,_⟩ := hgt_V5_six_union_minimum ha hb ga gb
  refine ⟨P,Q,R,S,u,v,i,j,m,n,?_⟩
  intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr h g
  have e := same_half_bound hp hq tp hr hs tr (by rw [h,g]; exact square)
  rw [h,g] at e
  rcases le_total (H+G) (log 2) with cut|cut
  · rw [m cut]
    exact e.1 cut
  · rw [n cut]
    exact e.2 cut

end FormalResearch.Quantum.Renyi.Lower.Six
