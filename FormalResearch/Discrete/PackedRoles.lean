import FormalResearch.Discrete.StarMatching

/-!
# All pairs of leaves as simultaneous clocks

There is a coordinate for every leaf, a hub mask for every
coordinate, and a shared mask for every unordered pair.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


abbrev Pair (s : ℕ) := {ij : Fin s × Fin s // ij.1 < ij.2}
abbrev lo (g : Pair s) := g.val.1
abbrev hi (g : Pair s) := g.val.2
def count (s : ℕ) := Fintype.card (Pair s)

def directions (s : ℕ) : Fin s × Fin s ≃ Fin s ⊕ Pair s × Bool where
  toFun p :=
    if h : p.1 < p.2 then .inr (⟨p,h⟩,false)
    else if h : p.2 < p.1 then .inr (⟨(p.2,p.1),h⟩,true)
    else .inl p.1
  invFun
    | .inl i => (i,i)
    | .inr (g,false) => (lo g,hi g)
    | .inr (g,true) => (hi g,lo g)
  left_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with u|u|u
    · simp [u,lo,hi]
    · subst j; simp
    · simp [u,u.not_gt,lo,hi]
  right_inv := by
    rintro (i|⟨⟨⟨i,j⟩,v⟩,b⟩)
    · simp
    change i < j at v
    cases b <;> simp [lo,hi,v,v.not_gt]

theorem total_slots (s : ℕ) : s + 2*count s = s*s := by
  have n := Fintype.card_congr (directions s)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool,Nat.mul_comm _ 2] at n
  exact n.symm

abbrev LayoutOf (k s : ℕ) := Option (Fin s) ≃ Role k

def layoutOf (h : k+3 = s+1) : LayoutOf k s :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega)

def atLeaf (f : LayoutOf k s) (i : Fin s) := f (some i)
def center (f : LayoutOf k s) := f none

theorem leaf_ne (f : LayoutOf k s) {i j : Fin s} (h : i ≠ j) : atLeaf f i ≠ atLeaf f j :=
  f.injective.ne (by simpa using h)

theorem center_ne (f : LayoutOf k s) (i : Fin s) : atLeaf f i ≠ center f :=
  f.injective.ne (by simp)

theorem pair_spec (f : LayoutOf k s) (g : Pair s) :
    ∃ σ : Equiv.Perm (Role k), σ (core 0) = atLeaf f (lo g) ∧
      σ (core 1) = atLeaf f (hi g) ∧ σ (core 2) = center f :=
  triple_perm (leaf_ne f g.property.ne) (center_ne _ _) (center_ne _ _)

def basis (f : LayoutOf k s) (g : Pair s) := Classical.choose (pair_spec f g)

theorem basis_lo (f : LayoutOf k s) (g : Pair s) :
    basis f g (core 0) = atLeaf f (lo g) := (Classical.choose_spec (pair_spec f g)).1

theorem basis_hi (f : LayoutOf k s) (g : Pair s) :
    basis f g (core 1) = atLeaf f (hi g) := (Classical.choose_spec (pair_spec f g)).2.1

theorem basis_hub (f : LayoutOf k s) (g : Pair s) :
    basis f g (core 2) = center f := (Classical.choose_spec (pair_spec f g)).2.2

end FormalResearch.Discrete.Tight.Packed
