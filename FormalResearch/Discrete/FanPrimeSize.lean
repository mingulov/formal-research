import FormalResearch.Discrete.FanPrimeUniform

/-!
# Size of the active part

Count exactly the vertices in branching stars. Extending
the histogram by zero does not change this count.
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



def activeSize (D : Pattern 2 I E) :=
  ∑ i, if 2 ≤ (children D i).card then (children D i).card+1 else 0

def sameBranches (D : Pattern 2 I E) (D' : Pattern 2 I' E') :=
  ∀ j, 2 ≤ j → degreeCount D j = degreeCount D' j

theorem active_histogram (D : Pattern 2 I E) (h : largestBranch D ≤ m) :
    activeSize D = ∑ j ∈ Ico 2 (m+1), (j+1)*degreeCount D j := by
  let v (k : ℕ) := if 2 ≤ k then k+1 else 0
  have t (i : I) (u : i ∈ (univ : Finset I)) : (children D i).card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=fun i => (children D i).card) u).trans h))
  have a : activeSize D = ∑ j ∈ range (m+1), v j * degreeCount D j := by
    unfold activeSize
    rw [← sum_fiberwise_of_maps_to t]
    apply sum_congr rfl
    intro j _
    refine (sum_congr rfl (g:=fun _ => v j) ?_).trans ?_
    · intro i e
      exact congrArg v (mem_filter.mp e).2
    rw [sum_const,smul_eq_mul,degreeCount,mul_comm]
  rw [a]
  have z : Ico 2 (m+1) ⊆ range (m+1) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  rw [← sum_subset z ?_]
  · exact sum_congr rfl fun j t => by simp [v,(mem_Ico.mp t).1]
  intro j u w
  have e := mem_range.mp u
  simp only [mem_Ico,not_and] at w
  simp [v,show ¬2 ≤ j by omega]

theorem active_one (h : 2 ≤ d) : activeSize (starCopies 1 d) = d+1 := by
  simp [activeSize,Fintype.sum_sum_type,copies_active,copies_dummy,h]

theorem active_tokens (D : Pattern 2 I E) (h : largestBranch D ≤ m) (b : ℕ) :
    tokenProduct (fun j => b^(j+1)) (degreeCount D) (m+1) = b^activeSize D := by
  simp only [tokenProduct,← pow_mul,active_histogram D h,Finset.prod_pow_eq_pow_sum]

theorem active_height {A : ℕ → ℕ} (h : largestBranch D ≤ m) {b : ℕ}
    (a : ∀ i, 2 ≤ i → A i ≤ b^(i+1)) :
    tokenProduct A (degreeCount D) (m+1) ≤ b^activeSize D := by
  rw [← active_tokens D h]
  exact prod_le_prod' fun i t => Nat.pow_le_pow_left (a i (mem_Ico.mp t).1) _
end FormalResearch.Discrete.Paths.Fan
