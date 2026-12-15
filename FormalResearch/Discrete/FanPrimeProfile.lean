import FormalResearch.Discrete.FanPrimeInjective

/-!
# Extract the active degree histogram

Use the product on degrees two and above. Adding larger
zero coordinates never changes the reading.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}


theorem profile_tall (h : largestBranch D < k) : degreeCount D k = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro i e t
  exact h.not_ge (t ▸ (le_sup (f:=fun i => (children D i).card) e))

theorem reading_histogram {A B : ℕ → ℕ} (a : largestBranch D ≤ m) (b : largestBranch D' ≤ m)
    (s : PrimeLadder A B) :
    exactReading A B (degreeCount D) (m+1) = exactReading A B (degreeCount D') (m+1) ↔
      ∀ j, 2 ≤ j → degreeCount D j = degreeCount D' j := by
  constructor
  · intro f j h
    by_cases t : j < m+1
    · exact reading_injective s f j h t
    rw [profile_tall (show largestBranch D < j by omega),
      profile_tall (show largestBranch D' < j by omega)]
  intro h
  exact prod_congr rfl fun j t => by rw [h _ (mem_Ico.mp t).1]

theorem exp_profile {A B : ℕ → ℕ} {u : ℕ → ℝ} (D : Pattern 2 I E) (m : ℕ)
    (a : ∀ j, j < 2 → u j = 0)
    (b : ∀ j, 2 ≤ j → exp (u j) = (A j:ℝ)/(B j:ℝ)) :
    exp (∑ j ∈ range (m+1), (degreeCount D j:ℝ)*u j) =
    exactReading A B (degreeCount D) (m+1) := by
  have t : Ico 2 (m+1) ⊆ range (m+1) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  rw [← sum_subset t ?_,Real.exp_sum]
  · apply prod_congr rfl
    intro j h
    rw [Real.exp_nat_mul,b _ (mem_Ico.mp h).1]
  intro j h z
  rw [a _ (by have := mem_range.mp h; simp at z; omega),mul_zero]

theorem price_profile {A B : ℕ → ℕ} (g : DisjointStars D) (h : largestBranch D ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (f : ∀ j, 2 ≤ j → pointPrice (starCopies 1 j) p R = (A j:ℝ)/(B j:ℝ)) :
    pointPrice D p R = exactReading A B (degreeCount D) (m+1) := by
  rw [forest_price g h hp pl e]
  apply exp_profile
  · intro j q
    simp [degreeTax,q.not_ge]
  intro j t
  have v := star_point_price t hp pl e 1
  rw [Nat.cast_one,one_mul] at v
  rw [degreeTax,if_pos t,← v,f j t]
end FormalResearch.Discrete.Paths.Fan
