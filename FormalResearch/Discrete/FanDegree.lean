import FormalResearch.Discrete.FanGlobal

/-!
# Bounded degree and matching exponential order for cycles

Count distinct neighbors, not edge indices. The active later rows
pay a factor polynomial in the maximum degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def children (A : Pattern 2 I E) (i : I) := univ.filter (fun j => i ∈ parents A j)

def Bounded (A : Pattern 2 I E) (k : ℕ) :=
  (∀ i, (parents A i).card ≤ k) ∧ (∀ i, (children A i).card ≤ k)

def UnitPrice (k : ℕ) := 4 * budgetLoss (k*k) k

variable {A : Pattern 2 I E}

theorem child_iff (A : Pattern 2 I E) (i j : I) :
    j ∈ children A i ↔ i ∈ parents A j := by simp [children]

theorem overlap_degree (h : Bounded A k) (i : I) :
    (touches (parents A) i).card ≤ k*k := by
  have g : touches (parents A) i ⊆ (parents A i).biUnion (children A) := by
    intro j hj
    obtain ⟨x,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x,a,(child_iff A _ _).mpr b⟩
  exact ((card_le_card g).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => h.2 j))).trans
    (Nat.mul_le_mul_right _ (h.1 _))

theorem unit_ge (k : ℕ) : 1 ≤ UnitPrice k := by
  unfold UnitPrice
  linarith [budget_ge (k*k) k]

theorem degree_upper (h : Bounded A k) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R) :
    Atomic A p R (UnitPrice k ^ (targets (parents A)).card) :=
  row_upper A hp (fun i _ => overlap_degree h i) h.1

variable [NeZero t]

theorem next_injective : Function.Injective (nextSite (t:=t)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  cases a <;> cases b <;> simp [nextSite] at e ⊢ <;> exact e

theorem ring_degree (t : ℕ) [NeZero t] : Bounded (ringPattern t) 2 := by
  constructor
  · intro j
    rw [← later_price]
    exact (ring_costs _).2.le
  intro i
  have s : children (ringPattern t) i ⊆ {i} ∪ univ.filter (fun j => nextSite j = i) := by
    intro j hj
    rw [child_iff,ring_parents,mem_insert,mem_singleton] at hj
    rcases hj with h|h
    · exact mem_union_left _ (mem_singleton.mpr h.symm)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  refine ((card_le_card s).trans (card_union_le _ _)).trans ?_
  rw [card_singleton]
  refine Nat.add_le_add_left (m:=1) ?_ 1
  apply card_le_one.mpr
  intro a ha b hb
  exact next_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem cycle_upper (t : ℕ) [NeZero t] {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R) :
    Atomic (ringPattern t) p R ((5760:ℝ)^(2*t)) := by
  have z : UnitPrice 2 = 5760 := by norm_num [UnitPrice,budgetLoss]
  rw [← z]
  apply enlarge (degree_upper (ring_degree t) hp)
  apply pow_le_pow_right₀ (unit_ge _)
  simpa [Site,Nat.mul_comm] using card_le_univ (targets (parents (ringPattern t)))

end FormalResearch.Discrete.Paths.Fan
