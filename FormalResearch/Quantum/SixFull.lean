import FormalResearch.Quantum.SixCertified

/-!
# HGT (V.15) at six without domain or class restrictions

The independent finite CQ inputs may have arbitrary priors.
On the full square the minimum is attained by two fair qubits.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem full_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S)) (output P Q R S) :=
  hgt_V5_six_of_triangle triangle_certificate hp hq tp hr hs tr

/-- Literal fair-input specialization; no hypothesis on spectral type. -/
theorem hgt_V5_six
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := entropy 6 (cq p q)
    let G := entropy 6 (cq r s)
    let Z := entropy 6 (cq (xorZero p q r s) (xorOne p q r s))
    (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
    (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z) := by
  have g : (0:ℝ) ≤ 1/2 := by norm_num
  exact full_bound (hp.smul g) (hq.smul g) (fair_trace tp tq)
    (hr.smul g) (hs.smul g) (fair_trace tr ts)

theorem hgt_V5_six_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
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
  have e := full_bound hp hq tp hr hs tr
  rw [h,g] at e
  rcases le_total (H+G) (log 2) with cut|cut
  · rw [m cut]
    exact e.1 cut
  · rw [n cut]
    exact e.2 cut

end FormalResearch.Quantum.Renyi.Lower.Six
