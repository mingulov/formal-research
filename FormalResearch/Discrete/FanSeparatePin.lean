import FormalResearch.Discrete.FanForestBuild

/-!
# Reserving a scope for later pins

Applying a bound to a disjoint additional pin factors the prior,
not the candidate sampler. This is the tensorization direction
that a product construction alone does not address.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


def reserve (D : Pattern 2 I E) (S : Finset I) (T : Scope 2 I) :=
  ∀ i ∈ S, ∀ j, Disjoint (T j) (branchSet D i j)

def ReservedBound (D : Pattern 2 I E) (S : Finset I) (p : Fin 2 → Law V) (P C : ℝ)
    (μ : Law (Assignment 2 I V)) :=
  ∀ T, reserve D S T → ∀ a,
    P^Paths.price (paths D) T * μ.mass (pin T a) ≤ C * (Paths.prior p).mass (pin T a)

def includePin (T K : Scope 2 I) : Scope 2 I := fun j => T j ∪ K j

omit [Fintype I] [Fintype V] in
theorem pin_meet (h : ∀ j, Disjoint (T j) (K j)) (a b : Assignment 2 I V) :
    pin (includePin T K) (cut K a b) = (fun z => pin T a z ∧ pin K b z) := by
  ext z
  constructor
  · intro r
    constructor
    · intro j i hi
      simpa only [cut,if_neg (disjoint_left.mp (h j) hi)] using
        r j i (mem_union_left _ hi)
    · intro j i hi
      simpa only [cut,if_pos hi] using r j i (mem_union_right _ hi)
  rintro ⟨r,t⟩ j i hi
  unfold cut
  split
  · exact t j i (by assumption)
  · rename_i u
    exact r j i ((mem_union.mp hi).resolve_right u)

omit [Fintype I] in
theorem include_price (h : ∀ j, Disjoint (T j) (K j)) (w : Assignment 2 I ℕ) :
    Paths.price w (includePin T K) = Paths.price w T + Paths.price w K := by
  simp only [Paths.price,includePin,sum_union (h _),sum_add_distrib]

theorem extend_reserved {ν : Law (Assignment 2 I V)} (h : ReservedBound D S p P C ν)
    (u : reserve D S T) (v : reserve D S K) (z : ∀ j, Disjoint (T j) (K j))
    (a b : Assignment 2 I V) :
    P^Paths.price (paths D) K * (P^Paths.price (paths D) T *
      ν.mass (fun y => pin T a y ∧ pin K b y)) ≤
      C * (Paths.prior p).mass (pin T a) * (Paths.prior p).mass (pin K b) := by
  have t : reserve D S (includePin T K) :=
    fun i hi j => disjoint_union_left.mpr ⟨u i hi j,v i hi j⟩
  have g := h _ t (cut K a b)
  rw [pin_meet z,include_price z,pow_add,mul_assoc,independent_pin p K b (pin T a) ?_,
    ← mul_assoc C] at g
  · rw [mul_left_comm]
    exact g
  · intro x y
    have e (j) (i) (hi : i ∈ T j) : cut K x y j i = x j i :=
      if_neg (disjoint_left.mp (z j) hi)
    exact ⟨fun l j i hi => (e j i hi).symm.trans (l j i hi),
      fun l j i hi => (e j i hi).trans (l j i hi)⟩

omit [Fintype V] in
theorem reserve_next (g : DisjointStars D) (n : i ∉ S) (u : reserve D (insert i S) T)
    (k : ∀ j, K j ⊆ branchSet D i j) :
    reserve D S K ∧ ∀ j, Disjoint (T j) (K j) := by
  refine ⟨?_,fun j => (u i (mem_insert_self _ _) j).mono_right (k j)⟩
  intro l hl j
  have e : i ≠ l := fun h => n (h.symm ▸ hl)
  exact (separate_stars g e j).mono_left (k j)
end FormalResearch.Discrete.Paths.Fan
