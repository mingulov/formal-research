import FormalResearch.Quantum.LowerFivePSC

/-!
# Attainment and the sharp minimum in every entropy fiber

Choose actual fair two-dimensional branch states. Compare the
result against every finite binary CQ pair with the same two input
entropies, including those with arbitrary priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Exact.le {H G Z W : ℝ} (s : Exact H G Z) (t : Statement H G W) : Z ≤ W := by
  rcases le_total (H+G) (log 2) with h|h
  · rw [s.1 h]; exact t.1 h
  · rw [s.2 h]; exact t.2 h

def output (P Q : Sq ι) (R S : Sq κ) :=
  entropy 5 (cq (xorZero P Q R S) (xorOne P Q R S))

theorem sharp_low {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) (l : H+G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      entropy 5 (cq (half P) (half Q)) = H ∧ entropy 5 (cq (half R) (half S)) = G ∧
      ClassicalShape (half P) (half Q) ∧ ClassicalShape (half R) (half S) ∧
      Exact H G (output (half P) (half Q) (half R) (half S)) := by
  obtain ⟨P,Q,u,a,c⟩ := bsc_exists ha hb
  obtain ⟨R,S,v,b,d⟩ := bsc_exists ga gb
  refine ⟨P,Q,R,S,u,v,a,b,c,d,?_⟩
  have t := matrix_rigidity u.hp u.hq u.tr v.hp v.hq v.tr
  dsimp only at t
  rw [a,b] at t
  exact t.mpr (Or.inr (Or.inr (Or.inl ⟨l,c,d⟩)))

theorem sharp_high {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) (l : log 2 ≤ H+G) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      entropy 5 (cq (half P) (half Q)) = H ∧ entropy 5 (cq (half R) (half S)) = G ∧
      DualShape (half P) (half Q) ∧ DualShape (half R) (half S) ∧
      Exact H G (output (half P) (half Q) (half R) (half S)) := by
  obtain ⟨P,Q,u,a,c⟩ := psc_exists ha hb
  obtain ⟨R,S,v,b,d⟩ := psc_exists ga gb
  refine ⟨P,Q,R,S,u,v,a,b,c,d,?_⟩
  have t := matrix_rigidity u.hp u.hq u.tr v.hp v.hq v.tr
  dsimp only at t
  rw [a,b] at t
  exact t.mpr (Or.inr (Or.inr (Or.inr ⟨l,c,d⟩)))

theorem attainable {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      entropy 5 (cq (half P) (half Q)) = H ∧ entropy 5 (cq (half R) (half S)) = G ∧
      Exact H G (output (half P) (half Q) (half R) (half S)) := by
  rcases le_total (H+G) (log 2) with l|l
  · obtain ⟨P,Q,R,S,u,v,a,b,_,_,e⟩ := sharp_low ha hb ga gb l
    exact ⟨P,Q,R,S,u,v,a,b,e⟩
  · obtain ⟨P,Q,R,S,u,v,a,b,_,_,e⟩ := sharp_high ha hb ga gb l
    exact ⟨P,Q,R,S,u,v,a,b,e⟩

/-- An actual minimum, not an infimum or a limit of nearly optimal models. -/
theorem hgt_V5_five_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      entropy 5 (cq (half P) (half Q)) = H ∧ entropy 5 (cq (half R) (half S)) = G ∧
      Exact H G (output (half P) (half Q) (half R) (half S)) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        entropy 5 (cq A B) = H → entropy 5 (cq C D) = G →
        output (half P) (half Q) (half R) (half S) ≤ output A B C D := by
  obtain ⟨P,Q,R,S,u,v,a,b,e⟩ := attainable ha hb ga gb
  refine ⟨P,Q,R,S,u,v,a,b,e,?_⟩
  intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr h g
  apply e.le
  rw [← h,← g]
  exact arbitrary_priors hp hq tp hr hs tr

end FormalResearch.Quantum.Renyi.Lower.Five
