import FormalResearch.Discrete.FanTriangularScale

/-!
# Point prices depend on degree multiplicities

The log price of a forest with no shared leaves is a sum of
single-star prices. Isolates and leaves of degree one cost zero.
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


def degreeTax (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (j : ℕ) :=
  if 2 ≤ j then logTariff j p R else 0

def degreeCount (D : Pattern 2 I E) (j : ℕ) :=
  (univ.filter (fun i => (children D i).card = j)).card

theorem degree_histogram (D : Pattern 2 I E) (h : largestBranch D ≤ m) (v : ℕ → ℝ) :
    ∑ i, v (children D i).card = ∑ j ∈ range (m+1), (degreeCount D j:ℝ)*v j := by
  have t (i : I) (u : i ∈ (univ : Finset I)) : (children D i).card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=fun i => (children D i).card) u).trans h))
  rw [← sum_fiberwise_of_maps_to t]
  apply sum_congr rfl
  intro j _
  refine (sum_congr rfl (g:=fun _ => v j) ?_).trans ?_
  · intro i e
    exact congrArg v (mem_filter.mp e).2
  rw [sum_const,nsmul_eq_mul,degreeCount]

theorem forest_tariff (g : DisjointStars D) (h : largestBranch D ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (C : ℝ) :
    Atomic D p R C ↔ exp (∑ j ∈ range (m+1), (degreeCount D j:ℝ)*degreeTax p R j) ≤ C := by
  rw [← degree_histogram D h,Real.exp_sum]
  apply atomic_tensor_iff g hp pl e
  intro i c
  rw [degreeTax]
  split
  · rename_i k
    have r := branch_rect g (i:=i) (card_pos.mp (by omega))
    have s := one_copy (show 0 < (children D i).card by omega)
    have n := hp.trans_eq e.symm
    rw [← star_exp k hp pl e]
    exact ⟨star_mono r s (by rw [copies_active]) n,star_mono s r (by rw [copies_active]) n⟩
  rename_i k
  have t := each_star g hp pl e i
  rw [floor_small pl e k,inv_one] at t
  rw [exp_zero]
  exact ⟨cap_ge_one,enlarge t⟩

theorem forest_price (g : DisjointStars D) (h : largestBranch D ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    pointPrice D p R = exp (∑ j ∈ range (m+1), (degreeCount D j:ℝ)*degreeTax p R j) :=
  pointPrice_eq (forest_tariff g h hp pl e)
end FormalResearch.Discrete.Paths.Fan
