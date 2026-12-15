import FormalResearch.Quantum.SevenCertified

/-!
# HGT (V.15) at seven without domain or class restrictions

The independent finite CQ inputs may have arbitrary priors.
The signed crossing certificate applies to the whole square.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def output (P Q : Sq ι) (R S : Sq κ) :=
  entropy 7 (cq (xorZero P Q R S) (xorOne P Q R S))

def pscBound (H G : ℝ) :=
  H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G)))

theorem seam {H G : ℝ} (a : H+G = log 2) :
    bin (conv (inv H) (inv G)) = pscBound H G := by
  rw [pscBound,show log 2-H = G by linarith,show log 2-G = H by linarith,
    sub_eq_zero.mpr a,zero_add]
  congr 1
  unfold conv
  ring

theorem input_range (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    0 ≤ entropy 7 (cq P Q) ∧ entropy 7 (cq P Q) ≤ log 2 := by
  have e := (side hp hq tp).range
  have h : 0 < price P Q := by linarith [e.1]
  rw [price_entropy]
  constructor
  · rw [← eval_sixtyfour,eval_order (by norm_num) h]
    exact e.2
  · rw [← eval_one,eval_order h (by norm_num)]
    exact e.1

theorem full_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Statement (entropy 7 (cq P Q)) (entropy 7 (cq R S)) (output P Q R S) :=
  hgt_V5_seven_of_triangle triangle_certificate hp hq tp hr hs tr

/-- Literal fair-input specialization; no hypothesis on spectral type. -/
theorem hgt_V5_seven
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := entropy 7 (cq p q)
    let G := entropy 7 (cq r s)
    let Z := entropy 7 (cq (xorZero p q r s) (xorOne p q r s))
    (H+G ≤ log 2 → bin (conv (inv H) (inv G)) ≤ Z) ∧
    (log 2 ≤ H+G → H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))) ≤ Z) := by
  have g : (0:ℝ) ≤ 1/2 := by norm_num
  exact full_bound (hp.smul g) (hq.smul g) (fair_trace tp tq)
    (hr.smul g) (hs.smul g) (fair_trace tr ts)


end FormalResearch.Quantum.Renyi.Lower.Seven
