import FormalResearch.Quantum.PetzDoubled
import FormalResearch.Quantum.LowerSixPureSharp

/-!
# Comparison classes in the original Petz coordinates

Under the reciprocal-order correspondence the classical class maps
onto itself. The doubled commuting class at order six becomes the
unweighted cubic identity on the original Petz branches.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


variable {u : ℝ}

theorem sand_comm (e : Commute P Q) (t : ℝ) :
    let Z := value t (P+Q)
    Commute (Z*P*Z) (Z*Q*Z) := by
  let Z := value t (P+Q)
  have p : Commute Z P := ((Commute.refl P).add_left e.symm).cfc_real _
  have q : Commute Z Q := (e.add_left (Commute.refl Q)).cfc_real _
  have z : Commute Z Z := Commute.refl _
  have l := (z.mul_left p.symm).mul_left z
  exact (l.mul_right ((q.mul_left e).mul_left q)).mul_right l

theorem lifted_comm (e : Commute P Q) (m : ℕ) :
    Commute (lifted m P Q).1 (lifted m P Q).2 := by
  have g : Commute (root m P) (root m Q) := ((e.cfc_real _).symm.cfc_real _).symm
  let u := weight m (cost m P Q)
  exact sand_comm ((g.smul_left u).smul_right u) (shift m)

theorem tilted_comm (e : Commute A B) (m : ℕ) :
    Commute (tilted m A B).1 (tilted m A B).2 := by
  let u := 1/k m (cq A B)
  exact ((Commute.pow_pow (sand_comm e (exponent m)) m m).smul_left u).smul_right u

theorem Match.commute (s : Match m P Q A B u) (hm : 0 < m) :
    Commute A B ↔ Commute P Q := by
  constructor
  · intro h
    simpa only [s.right_inverse hm] using tilted_comm h m
  · intro h
    simpa only [s.left_inverse hm] using lifted_comm h m

theorem Match.reflects (s : Match 6 P Q A B u) :
    Six.Reflects A B ↔ Aligned P Q := by
  obtain ⟨_,_,p,q⟩ := coordinate_psd 6 s.down.left s.down.right
  dsimp only [Six.Reflects,Six.diagDual,Six.biasDual]
  rw [doubled_iff_aligned p q,(combined 6 A B).1,(combined 6 A B).2,
    aligned_scale_iff _ (by norm_num),s.zero,s.one,aligned_scale_iff _ s.pos,
    aligned_roots_iff s.petz.left s.petz.right (by decide)]

end FormalResearch.Quantum.Renyi.Petz
