import FormalResearch.Discrete.FanDegreeRatio

/-!
# Zero distance and exact invariance

Only the degrees at which the cutoff is not met contribute
to the distance. A zero distance makes all log changes vanish.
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


theorem degreeDistance_iff (D : Pattern 2 I E) (D' : Pattern 2 I' E') (m : ℕ) (P : ℝ) :
    degreeDistance D D' m P = 0 ↔
      ∀ j, j ≤ m → 2 ≤ j → ¬FullMixed j P → degreeCount D j = degreeCount D' j := by
  constructor
  · intro h j k l s
    let i : Mobile m P := ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le k),l,s⟩⟩
    have r := (scoreSize_single (mobileDelta D D' m P) i).trans_eq h
    have t : (degreeCount D j:ℝ) = degreeCount D' j :=
      sub_eq_zero.mp (abs_nonpos_iff.mp r)
    exact_mod_cast t
  intro h
  unfold degreeDistance scoreSize
  refine sum_eq_zero fun i _ => abs_eq_zero.mpr ?_
  have t := mobile_spec i
  rw [mobileDelta,degreeDelta,h _ t.1 t.2.1 t.2.2,sub_self]

theorem relative_stable (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) (z : degreeDistance D D' m P = 0)
    (e : Paths.density p R = P) (e' : Paths.density p R' = P)
    (h : rowMass p R = rowMass p R') :
    relativePrice D D' p R = relativePrice D D' p R' := by
  have t : mobileDelta D D' m P = fun _ => 0 :=
    funext fun i => abs_nonpos_iff.mp ((scoreSize_single _ i).trans_eq z)
  have f := relative_move g g' b b' hp pl e e' h
  rw [t] at f
  simp only [logScore,zero_mul,sum_const_zero,sub_zero] at f
  rw [relative_exp g g' b b' hp pl e,relative_exp g g' b b' hp pl e',log_exp,log_exp] at f
  rw [relative_exp g g' b b' hp pl e,relative_exp g g' b b' hp pl e',sub_eq_zero.mp f]
end FormalResearch.Discrete.Paths.Fan
