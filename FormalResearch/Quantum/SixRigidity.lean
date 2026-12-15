import FormalResearch.Quantum.SixFullSharp

/-!
# Characterization of the minimum as a single iff

A one-input endpoint is automatic. Otherwise a minimizing pair comes from one common type, even exactly on the seam.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Hits (H G Z : ℝ) :=
  (H+G ≤ log 2 → Z = bin (conv (inv H) (inv G))) ∧ (log 2 ≤ H+G → Z = pscBound H G)

theorem assemble_faces {H G Z : ℝ} {a b : Prop}
    (i : 0 ≤ H) (j : H ≤ log 2) (k : 0 ≤ G) (l : G ≤ log 2)
    (u : H+G ≤ log 2 → (Z = bin (conv (inv H) (inv G)) ↔
      H = 0 ∨ G = 0 ∨ a ∨ H+G = log 2 ∧ b))
    (v : log 2 ≤ H+G → (Z = pscBound H G ↔
      H = log 2 ∨ G = log 2 ∨ b ∨ H+G = log 2 ∧ a)) :
    Hits H G Z ↔ (H=0 ∨ H=log 2) ∨ (G=0 ∨ G=log 2) ∨
      (H+G ≤ log 2 ∧ a) ∨ log 2 ≤ H+G ∧ b := by
  unfold Hits
  rcases lt_trichotomy (H+G) (log 2) with h|h|h
  · have m : H ≠ log 2 := by linarith
    have n : G ≠ log 2 := by linarith
    simp [h.le,h.not_ge,h.ne,m,n,u h.le]
  · have m : H=log 2 ↔ G=0 := by constructor <;> intro f <;> linarith
    have n : G=log 2 ↔ H=0 := by constructor <;> intro f <;> linarith
    have t := u h.le
    rw [← seam h]
    simp only [m,n,t,h,le_refl,eq_self,true_implies,true_and,and_self]
    clear u v m n t
    tauto
  · have m : H ≠ 0 := by linarith
    have n : G ≠ 0 := by linarith
    simp [h.le,h.not_ge,h.ne',m,n,v h.le]

theorem input_limits (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1) :
    0 ≤ entropy 6 (cq P Q) ∧ entropy 6 (cq P Q) ≤ log 2 := by
  have n := side hp hq tp
  rw [price_entropy,← eval_thirtytwo,← eval_one,
    eval_order (by norm_num) n.pos,eval_order n.pos (by norm_num)]
  exact ⟨n.range.2,n.range.1⟩

theorem full_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let Z := entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))
    Hits H G Z ↔ (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ ClassicalShape P Q ∧ ClassicalShape R S) ∨
      (log 2 ≤ H+G ∧ DualShape P Q ∧ DualShape R S) := by
  obtain ⟨a,b⟩ := input_limits hp hq tp
  obtain ⟨c,d⟩ := input_limits hr hs tr
  exact assemble_faces a b c d (fun i => (direct_sharp hp hq tp hr hs tr i).2)
    (fun i => (reverse_sharp hp hq tp hr hs tr i).2)


end FormalResearch.Quantum.Renyi.Lower.Six
