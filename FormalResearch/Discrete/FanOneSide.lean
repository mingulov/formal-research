import FormalResearch.Discrete.FanUniformLeft

/-!
# One-sided degree control and the exact exceptional part

Only assume a bound on the number of earlier neighbors of each
later slot. Then a uniform pointwise cap exists exactly when the
number of rows incident to branching earlier slots is bounded.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

def incidences (A : Pattern 2 I E) := ∑ i ∈ forks A, (children A i).card

theorem core_le (A : Pattern 2 I E) : (core A).card ≤ incidences A := card_biUnion_le

theorem core_targets (A : Pattern 2 I E) :
    targets (parents (crop A (core A))) ⊆ core A := by
  intro j hj
  obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
  obtain ⟨e,rfl,_⟩ := mem_row.mp hi
  exact e.property

theorem region_upper (z : ∀ j, (parents A j).card ≤ k) (t : (core A).card ≤ d) :
    Universal A ((4 * budgetLoss d k)^d) := by
  let B := crop A (core A)
  have size : (targets (parents B)).card ≤ d := (card_le_card (core_targets A)).trans t
  have adj (i : I) (_ : i ∈ targets (parents B)) : (touches (parents B) i).card ≤ d := by
    refine le_trans (card_le_card ?_) size
    intro j hj
    obtain ⟨x,_,hx⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,x,hx⟩
  have rows (j : I) : (parents B j).card ≤ k :=
    (card_le_card (parents_crop A (core A) j)).trans (z j)
  intro V _ p R hp
  exact reattach hp (enlarge (row_upper B hp adj rows)
    (pow_le_pow_right₀ (by linarith [budget_ge d k]) size))

theorem uniform_incidences (k : ℕ) (C : ℝ) :
    ∃ b : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      (∀ j, (parents A j).card ≤ k) → Universal A C → incidences A ≤ b := by
  obtain ⟨m,left⟩ := uniform_left k C
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C^(2*k)) (penalty_gt k)
  obtain ⟨p,q,dens,test⟩ := binary_uniform_lower k
  refine ⟨n*m,?_⟩
  intro I E _ _ A z h
  have b : (forks A).card ≤ n := by
    by_contra! e
    have low := test A z C (h _ _ (by rw [dens]; linarith [height_lower k]))
    exact hn.not_ge ((pow_le_pow_right₀ (penalty_gt k).le e.le).trans low)
  have g := sum_le_card_nsmul (forks A) (fun i => (children A i).card) m
    (fun i _ => left A z h i)
  rw [nsmul_eq_mul] at g
  exact g.trans (Nat.mul_le_mul_right m b)

def UniformFamily (F : Family) :=
  ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
    F A → Universal A C

def LaterBound (F : Family) (k : ℕ) :=
  ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
    F A → ∀ j, (parents A j).card ≤ k

theorem bounded_iff_core {F : Family} (z : LaterBound F k) :
    UniformFamily F ↔
      ∃ b : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
        F A → (core A).card ≤ b := by
  constructor
  · rintro ⟨C,c⟩
    obtain ⟨b,t⟩ := uniform_incidences k C
    exact ⟨b,fun A h => (core_le A).trans (t A (z A h) (c A h))⟩
  · rintro ⟨b,t⟩
    exact ⟨(4*budgetLoss b k)^b,fun A h => region_upper (z A h) (t A h)⟩

theorem bounded_iff_incidences {F : Family} (z : LaterBound F k) :
    UniformFamily F ↔
      ∃ b : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
        F A → incidences A ≤ b := by
  constructor
  · rintro ⟨C,c⟩
    obtain ⟨b,t⟩ := uniform_incidences k C
    exact ⟨b,fun A h => t A (z A h) (c A h)⟩
  · rintro ⟨b,t⟩
    exact (bounded_iff_core z).mpr ⟨b,fun A h => (core_le A).trans (t A h)⟩

end FormalResearch.Discrete.Paths.Fan
