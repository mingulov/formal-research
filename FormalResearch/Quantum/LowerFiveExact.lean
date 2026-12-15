import FormalResearch.Quantum.LowerFiveOptimal

/-!
# An exact entropy equality test for arbitrary priors

Use the two original branch expressions. Each equality test at
the threshold agrees with the other, including both endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Exact (H G Z : ℝ) :=
  (H+G ≤ log 2 → Z = bin (conv (inv H) (inv G))) ∧
  (log 2 ≤ H+G → Z = H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G))))

variable {p q z d e f g : ℝ}

theorem eval_eq (hp : 0 < p) (hq : 0 < q) :
    evalH p = evalH q ↔ p = q := by
  constructor
  · intro l
    exact le_antisymm ((eval_order hq hp).mp l.ge) ((eval_order hp hq).mp l.le)
  · exact congrArg evalH

theorem scalar_exact (s : Feasible p d e) (r : Feasible q f g) (hz : 1 ≤ z)
    (m : 15*(z-1) = (p-1)*(q-1)+25*rawGap d e f g) :
    Exact (evalH p) (evalH q) (evalH z) ↔ Optimal p d e q f g := by
  have hp : 0 < p := by linarith [s.low]
  have hq : 0 < q := by linarith [r.low]
  have hr : 0 < z := by linarith
  have lo : evalH p+evalH q ≤ log 2 ↔ 16 ≤ p*q := by
    rw [← eval_mul hp hq,← eval_one,eval_order (by positivity) (by norm_num)]
    constructor <;> intro t <;> linarith
  have hi : log 2 ≤ evalH p+evalH q ↔ p*q ≤ 16 := by
    rw [← eval_mul hp hq,← eval_one,eval_order (by norm_num) (by positivity)]
    constructor <;> intro t <;> linarith
  have x := h_pos (mul_nonneg (pick_spec s.low s.high).1 (pick_spec r.low r.high).1)
  have y := h_pos (mul_nonneg (pick_spec s.dual.low s.dual.high).1
    (pick_spec r.dual.low r.dual.high).1)
  rw [Exact,lo,hi,conv_inv s.low s.high r.low r.high,eval_eq hr x,
    ← eval_dual hp,← eval_dual hq,conv_inv s.dual.low s.dual.high r.dual.low r.dual.high,
    ← eval_product hp hq,← eval_mul (mul_pos hp hq) y,eval_eq hr (by positivity)]
  constructor
  · intro h
    rcases le_total 16 (p*q) with l|l
    · exact (exact_low s r m l).mp (h.1 l)
    · exact (exact_high s r m l).mp (h.2 l)
  · exact fun h => ⟨fun l => (exact_low s r m l).mpr h,fun l => (exact_high s r m l).mpr h⟩

def spread (P Q : Sq ι) := x (total 5 P Q) (bias 5 P Q)-y (total 5 P Q) (bias 5 P Q)
def residue (P Q : Sq ι) := y (total 5 P Q) (bias 5 P Q)-FormalResearch.Quantum.Renyi.z (total 5 P Q) (bias 5 P Q)

theorem exact_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    Exact (entropy 5 (cq P Q)) (entropy 5 (cq R S))
      (entropy 5 (cq (xorZero P Q R S) (xorOne P Q R S))) ↔
    Optimal (price P Q) (spread P Q) (residue P Q)
      (price R S) (spread R S) (residue R S) := by
  simp only [price_entropy]
  have b := quantum_bounds hp hq tp hr hs tr
  refine scalar_exact (price_feasible hp hq tp) (price_feasible hr hs tr) b.2.2.1 ?_
  have e := fifth_gap hp hq tp hr hs tr
  rw [raw_gap_eq,becFive] at e
  unfold price spread residue
  linear_combination 240*e

end FormalResearch.Quantum.Renyi.Lower.Five
