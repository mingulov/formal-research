import FormalResearch.Discrete.PackedRoles

/-!
# Scalar response and its cyclic changes

Two independent scalar banks will be paired into the established
two-coordinate phase interface. All changes here are in Z/3.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


abbrev Scalar (k : ℕ) (J : Type) := (Role k → J) → Trice
abbrev Lights (s : ℕ) (J : Type) := Pair s → TripleTable J
abbrev Covers (s : ℕ) (J : Type) := Pair s → PairTable J
abbrev Spokes (s : ℕ) (J : Type) := Fin s → PairTable J

variable [NeZero l] (f : LayoutOf k s) (loc : Role k ≃ Fin r)
  (u : Fin l → Role k → J)

def delta (a : Role k) (t : Scalar k J) :=
  (∑ i, t (seen loc u ((loc a).val+1) i)) - ∑ i, t (seen loc u (loc a).val i)

theorem delta_add (a : Role k) (t z : Scalar k J) :
    delta loc u a (t+z) = delta loc u a t + delta loc u a z := by
  simp only [delta,Pi.add_apply,sum_add_distrib]
  abel

theorem delta_sub (a : Role k) (t z : Scalar k J) :
    delta loc u a (t-z) = delta loc u a t - delta loc u a z := by
  simp only [delta,Pi.sub_apply,sum_sub_distrib]
  abel

theorem delta_sum {α : Type} [Fintype α] (a : Role k) (t : α → Scalar k J) :
    delta loc u a (∑ j, t j) = ∑ j, delta loc u a (t j) := by
  simp only [delta,Finset.sum_apply,← sum_sub_distrib]
  rw [sum_comm]

def pairUp (t z : Scalar k J) : Rule k J := fun x => (t x,z x)

theorem delta_duo (a : Role k) (t z : Scalar k J) :
    turn loc u a (pairUp t z) = (delta loc u a t,delta loc u a z) := by
  apply Prod.ext <;> simp only [turn,delta,pairUp,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_sum,Prod.snd_sum]

def shared (g : Pair s) (M : PairTable J) : Scalar k J :=
  fun x => M (x (atLeaf f (lo g)),x (atLeaf f (hi g)))

def pulse (g : Pair s) (B : TripleTable J) : Scalar k J :=
  fun x => B (x (atLeaf f (lo g)),x (atLeaf f (hi g)),x (center f))

def spoke (i : Fin s) (N : PairTable J) : Scalar k J :=
  fun x => N (x (atLeaf f i),x (center f))

def wedge (i : Fin s) (g : Pair s) (B : TripleTable J) (M : PairTable J) : Scalar k J :=
  if i = lo g then shared f g M - pulse f g B
  else if i = hi g then shared f g M + pulse f g B
  else 0

def loadRow (B : Lights s J) (M : Covers s J) (i : Fin s) : Scalar k J :=
  ∑ g, wedge f i g (B g) (M g)

def row (B : Lights s J) (M : Covers s J) (N : Spokes s J) (i : Fin s) : Scalar k J :=
  spoke f i (N i) + loadRow f B M i

end FormalResearch.Discrete.Tight.Packed
