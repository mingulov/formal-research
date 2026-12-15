import FormalResearch.Quantum.PetzSymmetric
import FormalResearch.Quantum.PetzMinimum

/-!
# Sharp reciprocal-order Petz maxima with fair qubit inputs

Each branch is attained at every entropy pair in its closed half of
the square, and compares against competitors of any finite dimensions.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {H G J W : ℝ} {m : ℕ}

def UpperExact (b i : ℝ → ℝ) (conv : ℝ → ℝ → ℝ) (H G J : ℝ) :=
  (H+G ≤ log 2 → J = H+G-b (conv (i H) (i G))) ∧
  (log 2 ≤ H+G → J = log 2-b (conv (i (log 2-H)) (i (log 2-G))))

theorem UpperExact.max {b i : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (e : UpperExact b i c H G J) (z : Upper b i c H G W) : W ≤ J := by
  rcases le_total (H+G) (log 2) with t|t
  · rw [e.1 t]; exact z.1 t
  · rw [e.2 t]; exact z.2 t

def Attain (m : ℕ) (H G : ℝ) (b i : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :=
  ∃ P Q R S : Sq (Fin 2), FairBit P Q ∧ FairBit R S ∧
    up m (cq P Q) = H ∧ up m (cq R S) = G ∧
    UpperExact b i c H G (up m (cnot P Q R S)) ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A B : Sq ι) (C D : Sq κ), State A B → State C D →
      up m (cq A B) = H → up m (cq C D) = G →
      up m (cnot A B C D) ≤ up m (cnot P Q R S)

theorem hgt_V_17_four_maximum (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    Attain 4 H G bin inv conv := by
  obtain ⟨P,Q,R,S,s,t,g,k,x,y,a,b⟩ := symm_four ha hb ga gb
  have n : 0 < (4:ℕ) := by decide
  have p := tilted_match s n
  have q := tilted_match t n
  have r := (p.entropy_eq n).trans x
  have w := (q.entropy_eq n).trans y
  have c := p.chain q n
  rw [r,w] at c
  have e : UpperExact bin inv conv H G
      (up 4 (cnot (tilted 4 P Q).1 (tilted 4 P Q).2 (tilted 4 R S).1 (tilted 4 R S).2)) := by
    constructor
    · intro l; linarith [a l]
    · intro l; linarith [b l]
  refine ⟨_,_,_,_,⟨p.petz,fair_tilt s g n⟩,⟨q.petz,fair_tilt t k n⟩,r,w,e,?_⟩
  intro ι κ _ _ _ _ A B C D l f i j
  apply e.max
  rw [← i,← j]
  exact hgt_V_17_four l f

theorem hgt_V_17_five_maximum (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    Attain 5 H G Five.bin Five.inv Five.conv := by
  obtain ⟨P,Q,R,S,s,t,g,k,x,y,a,b⟩ := symm_five ha hb ga gb
  have n : 0 < (5:ℕ) := by decide
  have p := tilted_match s n
  have q := tilted_match t n
  have r := (p.entropy_eq n).trans x
  have w := (q.entropy_eq n).trans y
  have c := p.chain q n
  rw [r,w] at c
  have e : UpperExact Five.bin Five.inv Five.conv H G
      (up 5 (cnot (tilted 5 P Q).1 (tilted 5 P Q).2 (tilted 5 R S).1 (tilted 5 R S).2)) := by
    constructor
    · intro l; linarith [a l]
    · intro l; linarith [b l]
  refine ⟨_,_,_,_,⟨p.petz,fair_tilt s g n⟩,⟨q.petz,fair_tilt t k n⟩,r,w,e,?_⟩
  intro ι κ _ _ _ _ A B C D l f i j
  apply e.max
  rw [← i,← j]
  exact hgt_V_17_five l f


end FormalResearch.Quantum.Renyi.Petz
