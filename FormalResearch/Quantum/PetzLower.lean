import FormalResearch.Quantum.PetzInverse
import FormalResearch.Quantum.QuarticEquality
import FormalResearch.Quantum.FifthBEC
import FormalResearch.Quantum.SixthBEC
import FormalResearch.Quantum.SeventhBEC

/-!
# The lower erasure bound on (V.17)

Apply the down-arrow upper bound only after constructing the inverse
channel. The exact equality statement is first given in those coordinates.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u v : ℝ} {C D : Sq κ}

def floorH (m : ℕ) (H G : ℝ) :=
  H+G - bec m (exp ((1-(m:ℝ))*H)) (exp ((1-(m:ℝ))*G))

theorem erasure_transfer (s : State A B) (t : State C D) (lo : 4 ≤ m) (hi : m ≤ 7) :
    let Z := entropy m (cq (xorZero A B C D) (xorOne A B C D))
    let F := bec m (scalar m (cq A B)) (scalar m (cq C D))
    Z ≤ F ∧ (Z = F ↔ ErasureExperiment A B ∨ ErasureExperiment C D) := by
  have e : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨(binary_xor_four s.left s.right s.norm t.left t.right t.norm).2.2.1,
      erasure_four_iff s.left s.right s.norm t.left t.right t.norm⟩
  · exact ⟨(binary_xor_five s.left s.right s.norm t.left t.right t.norm).2.2.1,
      erasure_five_iff s.left s.right s.norm t.left t.right t.norm⟩
  · exact ⟨(binary_xor_six s.left s.right s.norm t.left t.right t.norm).2.2.1,
      erasure_six_iff s.left s.right s.norm t.left t.right t.norm⟩
  · exact ⟨(binary_xor_seven s.left s.right s.norm t.left t.right t.norm).2.2.1,
      erasure_seven_iff s.left s.right s.norm t.left t.right t.norm⟩

theorem Match.bec (s : Match m P Q A B u) (t : Match m R S C D v)
    (lo : 4 ≤ m) (hi : m ≤ 7) :
    let J := up m (cnot P Q R S)
    let L := floorH m (up m (cq P Q)) (up m (cq R S))
    L ≤ J ∧ (J = L ↔ ErasureExperiment A B ∨ ErasureExperiment C D) := by
  have n : 0 < m := by omega
  obtain ⟨a,b⟩ := erasure_transfer s.down t.down lo hi
  have h := s.chain t n
  rw [s.entropy_eq n,t.entropy_eq n] at h
  dsimp only [floorH]
  rw [s.entropy_eq n,t.entropy_eq n,← b]
  simp only [scalar] at a ⊢
  constructor
  · linarith
  · constructor <;> intro k <;> linarith

theorem hgt_V_17_bec (s : State P Q) (t : State R S) (lo : 4 ≤ m) (hi : m ≤ 7) :
    floorH m (up m (cq P Q)) (up m (cq R S)) ≤ up m (cnot P Q R S) := by
  have n : 0 < m := by omega
  exact ((lifted_match n s).bec (lifted_match n t) lo hi).1

theorem hgt_V_17_bec_fair
    (hp : P.PosSemidef) (tp : P.trace = 1) (hq : Q.PosSemidef) (tq : Q.trace = 1)
    (hr : R.PosSemidef) (tr : R.trace = 1) (hs : S.PosSemidef) (ts : S.trace = 1)
    (lo : 4 ≤ m) (hi : m ≤ 7) :
    let p := (1/2:ℝ) • P
    let q := (1/2:ℝ) • Q
    let r := (1/2:ℝ) • R
    let s := (1/2:ℝ) • S
    let H := up m (cq p q)
    let G := up m (cq r s)
    let a := exp ((1-(m:ℝ))*H)
    let b := exp ((1-(m:ℝ))*G)
    let δ : ℝ := 2/2^m
    H+G-log ((δ-a)*(δ-b)/(1-δ)+δ)/(1-(m:ℝ)) ≤ up m (cnot p q r s) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  exact hgt_V_17_bec ⟨hp.smul h,hq.smul h,fair_trace tp tq⟩
    ⟨hr.smul h,hs.smul h,fair_trace tr ts⟩ lo hi


end FormalResearch.Quantum.Renyi.Petz
