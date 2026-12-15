import FormalResearch.Quantum.PetzMatchClass
import FormalResearch.Quantum.PetzDownRegion

/-!
# Two order-six subregions and their union

The classical branch controls the full entropy square when one pair
commutes. The complementary branch does the same under the cubic
P²Q = PQ². No assumption is imposed on the other input.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


inductive Model
  | classical
  | aligned
  | either

def Model.petz (k : Model) (P Q : Sq ι) :=
  match k with
  | .classical => Commute P Q
  | .aligned => Aligned P Q
  | .either => Commute P Q ∨ Aligned P Q

def Model.sandwiched (k : Model) (P Q : Sq ι) :=
  match k with
  | .classical => Commute P Q
  | .aligned => Six.Reflects P Q
  | .either => Commute P Q ∨ Six.Reflects P Q

def directH (H G : ℝ) := Six.bin (conv (Six.inv H) (Six.inv G))

def pureH (H G : ℝ) := Six.bin (conv (Six.inv (log 2-H)) (Six.inv (log 2-G)))

def Model.cap (k : Model) (H G J : ℝ) :=
  match k with
  | .classical => J ≤ H+G-directH H G
  | .aligned => J ≤ log 2-pureH H G
  | .either => Upper Six.bin Six.inv conv H G J

def Model.band (k : Model) (H G J : ℝ) :=
  (0 ≤ H ∧ H ≤ log 2) ∧ (0 ≤ G ∧ G ≤ log 2) ∧ floorH 6 H G ≤ J ∧ k.cap H G J

variable {u v : ℝ} {C D : Sq κ}

theorem Match.comparison (s : Match 6 P Q A B u) (k : Model) :
    k.sandwiched A B ↔ k.petz P Q := by
  cases k
  · exact s.commute (by decide)
  · exact s.reflects
  · exact or_congr (s.commute (by decide)) s.reflects

theorem Model.upper (k : Model) (s : Match 6 P Q A B u) (t : Match 6 R S C D v)
    (e : k.petz P Q ∨ k.petz R S) :
    k.cap (up 6 (cq P Q)) (up 6 (cq R S)) (up 6 (cnot P Q R S)) := by
  have n : 0 < (6:ℕ) := by decide
  have g := ((s.comparison k).or (t.comparison k)).mpr e
  rw [s.entropy_eq n,t.entropy_eq n,s.cnot_output t n]
  let X := entropy 6 (cq A B)
  let Y := entropy 6 (cq C D)
  let Z := output 6 A B C D
  have i (c : Commute A B ∨ Commute C D) : directH X Y ≤ Z :=
    Six.direct_entropy s.down.left s.down.right s.down.norm t.down.left t.down.right t.down.norm c
  have j (c : Six.Reflects A B ∨ Six.Reflects C D) :
      X+Y-log 2+pureH X Y ≤ Z :=
    Six.reflected_entropy s.down.left s.down.right s.down.norm t.down.left t.down.right t.down.norm c
  cases k
  · exact sub_le_sub_left (i g) _
  · change X+Y-Z ≤ log 2-pureH X Y
    linarith [j g]
  · have f : Six.Statement X Y Z := by
      rcases g with (p|q)|(p|q)
      · exact Six.arbitrary_priors s.down.left s.down.right s.down.norm
          t.down.left t.down.right t.down.norm (Or.inl p)
      · exact Six.arbitrary_reflected s.down.left s.down.right s.down.norm
          t.down.left t.down.right t.down.norm (Or.inl q)
      · exact Six.arbitrary_priors s.down.left s.down.right s.down.norm
          t.down.left t.down.right t.down.norm (Or.inr p)
      · exact Six.arbitrary_reflected s.down.left s.down.right s.down.norm
          t.down.left t.down.right t.down.norm (Or.inr q)
    change Upper Six.bin Six.inv Six.conv X Y (X+Y-Z)
    exact ⟨fun a => sub_le_sub_left (f.1 a) _,fun a => by linarith [f.2 a]⟩

end FormalResearch.Quantum.Renyi.Petz
