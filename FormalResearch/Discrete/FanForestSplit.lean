import FormalResearch.Discrete.FanCommonLog

/-!
# Disjoint stars with unrelated degrees

The earlier sites need not all be active. A later site has at most
one distinct parent; duplicate edges and isolates cause no difficulty.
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


def DisjointStars (D : Pattern 2 I E) := ∀ j, (parents D j).card ≤ 1

def branchSet (D : Pattern 2 I E) (i : I) := sides ({i} : Finset I) (children D i)

theorem one_parent (g : DisjointStars D) {j : I} (h : j ∈ children D i) :
    parents D j = {i} := by
  have t := (child_iff _ _ _).mp h
  ext a
  exact ⟨fun u => mem_singleton.mpr (card_le_one_iff.mp (g j) u t),
    fun u => (mem_singleton.mp u).symm ▸ t⟩

theorem separate_stars (g : DisjointStars D) {k : I} (e : i ≠ k) (t : Fin 2) :
    Disjoint (branchSet D i t) (branchSet D k t) := by
  fin_cases t
  · apply disjoint_left.mpr
    intro j h h'
    have v := (child_iff D i j).mp h
    rw [one_parent g (show j ∈ children D k from h')] at v
    exact e (mem_singleton.mp v)
  · change Disjoint ({i} : Finset I) {k}
    simp [e]

theorem branch_rect (g : DisjointStars D) (h : (children D i).Nonempty) :
    Rectangle (crop D (children D i)) {i} (children D i) := by
  refine ⟨singleton_nonempty _,h,?_⟩
  intro j
  split
  · rename_i v
    rw [← one_parent g v]
    refine Subset.antisymm (parents_crop _ _ _) ?_
    intro z hz
    obtain ⟨e,k,u⟩ := mem_row.mp hz
    exact mem_row.mpr ⟨⟨e,k.symm ▸ v⟩,k,u⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨e,k,_⟩ := mem_row.mp ha
  change D 0 e.val = j at k
  exact (by assumption : j ∉ children D i) (k ▸ e.property)

theorem each_star (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (i : I) :
    Atomic (crop D (children D i)) p R (rowFloor p R P (children D i).card)⁻¹ := by
  by_cases z : 2 ≤ (children D i).card
  · exact star_rejected (branch_rect g (card_pos.mp (by omega))) z hp pl e
  rw [floor_small pl e z,inv_one]
  apply unit_law _ p R (by rwa [e])
  intro a b _
  exact card_le_one_iff.mp (by omega : (children D i).card ≤ 1) a.property b.property

theorem glue_cost (p : Fin 2 → Law V) (T S : Scope 2 I) (z : Assignment 2 I V)
    {w v u : Assignment 2 I ℕ} (a : ∀ j i, w j i ≤ u j i) (b : ∀ j i, v j i ≤ u j i)
    (pos : 0 < P) (one : P ≤ 1) {μ ν : Law (Assignment 2 I V)}
    (l : P^Paths.price w (outer T S) * μ.mass (pin (outer T S) z) ≤
      A * (Paths.prior p).mass (pin (outer T S) z))
    (h : P^Paths.price v (innerPart T S) * ν.mass (pin (innerPart T S) z) ≤
      B * (Paths.prior p).mass (pin (innerPart T S) z)) :
    P^Paths.price u T * (glue S μ ν).mass (pin T z) ≤ A*B * (Paths.prior p).mass (pin T z) := by
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one pos.le one (glue_price a b T S)) (Law.mass_nonneg _ _)).trans ?_
  rw [glue_mass,pow_add,mul_mul_mul_comm,glue_prior p T S]
  exact (mul_le_mul l h (mul_nonneg (pow_nonneg pos.le _) (Law.mass_nonneg _ _))
    ((mul_nonneg (pow_nonneg pos.le _) (Law.mass_nonneg _ _)).trans l)).trans_eq (by ring)
end FormalResearch.Discrete.Paths.Fan
