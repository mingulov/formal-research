import FormalResearch.Quantum.PetzWholeFloor

/-!
# Fixed-input-entropy interpolation

At one endpoint the flagged input is an erasure. At the other it is
the target model, with the flag assigned weight zero. Continuity
fills the interval without requiring joint-cost monotonicity.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


structure Path (m : ℕ) (P Q : ℝ → Sq ι) (R S : Sq κ) (T : ℝ) : Prop where
  domain : 0 ≤ T
  fair : ∀ x ∈ Set.Icc 0 T, FairBit (P x) (Q x)
  swap : ∀ x ∈ Set.Icc 0 T, Swaps (P x) (Q x)
  start : ErasureExperiment (P 0) (Q 0)
  first : ContinuousOn (fun x => upK m (cq (P x) (Q x))) (Set.Icc 0 T)
  joint : ContinuousOn (fun x => upK m (cnot (P x) (Q x) R S)) (Set.Icc 0 T)
  bounded : ∀ x ∈ Set.Icc 0 T, upK m (cq (P x) (Q x)) ≤ upK m (cq (P T) (Q T))
  last : upK m (cq (P T) (Q T)) < 2^m/2 ∨ ErasureExperiment (P T) (Q T)

variable {T J : ℝ} {M N : ℝ → Sq ι}

theorem flag_end (s : State P Q) (t : State R S) (hm : 0 < m) :
    up m (cq (flag 1 P blank) (flag 1 Q blank)) = up m (cq P Q) ∧
    up m (cnot (flag 1 P blank) (flag 1 Q blank) R S) = up m (cnot P Q R S) := by
  constructor
  · rw [up,flag_cost zero_le_one le_rfl s blank_fair.1 hm,up]
    simp
  · rw [up,flag_cnot zero_le_one le_rfl s blank_fair.1 t hm,up]
    simp

theorem Path.fill (p : Path m M N R S T) (t : State R S) (hm : 1 < m)
    (l : floorH m (up m (cq (M T) (N T))) (up m (cq R S)) ≤ J)
    (u : J ≤ up m (cnot (M T) (N T) R S)) :
    ∃ P Q : Sq (ι ⊕ Fin 1), FairBit P Q ∧ Swaps P Q ∧
      up m (cq P Q) = up m (cq (M T) (N T)) ∧ up m (cnot P Q R S) = J := by
  have n : 0 < m := by omega
  have a : T ∈ Set.Icc 0 T := ⟨p.domain,le_rfl⟩
  have b : 0 ∈ Set.Icc 0 T := ⟨le_rfl,p.domain⟩
  have s := p.fair T a
  obtain ⟨i,j⟩ := flag_end s.1 t n
  rcases p.last with d|d
  · obtain ⟨w,c,f,e⟩ := mixture_weight p.domain p.first p.bounded d
    have r (x) (hx : x ∈ Set.Icc 0 T) :=
      flag_fair (e x hx).1 (e x hx).2.1 (p.fair x hx) blank_fair
    have k (x) (hx : x ∈ Set.Icc 0 T) :
        up m (cq (flag (w x) (M x) blank) (flag (w x) (N x) blank)) = up m (cq (M T) (N T)) := by
      rw [up,flag_cost (e x hx).1 (e x hx).2.1 (p.fair x hx).1 blank_fair.1 n,
        blank_cost n,(e x hx).2.2,up]
    have g := interpolate_flag (fun x hx => (p.fair x hx).1) t p.joint c
      (fun x hx => ⟨(e x hx).1,(e x hx).2.1⟩) n
    have q := erasure_endpoint (r 0 b).1 t (erased_flag (e 0 b).1 (e 0 b).2.1 p.start) hm
    rw [k 0 b] at q
    obtain ⟨x,hx,z⟩ := intermediate_value_Icc p.domain g
      (show J ∈ Set.Icc _ _ from ⟨q.le.trans l,by rw [f,j]; exact u⟩)
    exact ⟨_,_,r x hx,flag_swap _ (p.swap x hx) blank_swap,k x hx,z⟩
  · have h := erasure_endpoint s.1 t d hm
    exact ⟨_,_,flag_fair zero_le_one le_rfl s blank_fair,flag_swap _ (p.swap T a) blank_swap,
      i,j.trans (le_antisymm (h.le.trans l) u)⟩

end FormalResearch.Quantum.Renyi.Petz
