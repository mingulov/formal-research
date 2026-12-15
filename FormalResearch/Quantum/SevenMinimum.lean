import FormalResearch.Quantum.PetzSevenMaximum

/-!
# Sharp order-seven XOR minima

The swapping symmetry of the Petz witnesses certifies that
transporting to the sandwiched picture preserves the fair priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem hgt_V5_seven_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Petz.FairBit P Q ∧ Petz.FairBit R S ∧
      entropy 7 (cq P Q) = H ∧ entropy 7 (cq R S) = G ∧
      (H+G ≤ log 2 → output P Q R S = bin (conv (inv H) (inv G))) ∧
      (log 2 ≤ H+G → output P Q R S = pscBound H G) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        entropy 7 (cq A B) = H → entropy 7 (cq C D) = G →
        output P Q R S ≤ output A B C D := by
  obtain ⟨P,Q,R,S,h,g,i,j,x,y,e⟩ := Petz.joint_optima ha hb ga gb
  have n : 0 < (7:ℕ) := by decide
  have a := Petz.lifted_match n h.1
  have b := Petz.lifted_match n g.1
  refine ⟨_,_,_,_,(i.lifted h.1 7).fair a.down,(j.lifted g.1 7).fair b.down,
    (a.entropy_eq n).symm.trans x,(b.entropy_eq n).symm.trans y,?_,?_,?_⟩
  · intro l
    have d := a.parity b n
    rw [x,y,e.1 l] at d
    unfold Petz.output at d
    unfold output
    linarith
  · intro l
    have d := a.parity b n
    rw [x,y,e.2 l] at d
    unfold Petz.output at d
    unfold output pscBound
    linarith
  · intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr i j
    have z := full_bound hp hq tp hr hs tr
    rw [i,j] at z
    have d := a.parity b n
    rw [x,y] at d
    unfold Petz.output at d
    unfold output at z ⊢
    rcases le_total (H+G) (log 2) with l|l
    · linarith only [e.1 l,d,z.1 l]
    · linarith only [e.2 l,d,z.2 l]


end FormalResearch.Quantum.Renyi.Lower.Seven
