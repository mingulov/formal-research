import FormalResearch.Discrete.FanDegreeDistance

/-!
# Six letters separate all nonequivalent forests

For every real density, the profile criterion is necessary
even with both indexed margins and full support required.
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


theorem relative_separation (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) (u : 0 < degreeDistance D D' m P) :
    ∃ w : ProbeLaw, (∀ j i, 0 < (w j).p i) ∧
      Paths.density w blockProbe = P ∧ Paths.density w spreadProbe = P ∧
      rowMass w blockProbe = rowMass w spreadProbe ∧
      columnMass w blockProbe = columnMass w spreadProbe ∧
      relativePrice D D' w blockProbe ≠ relativePrice D D' w spreadProbe := by
  obtain ⟨w,_,h,_⟩ := uniform_tests m hp pl
  obtain ⟨i,l⟩ := probe_separation w h (v:=mobileDelta D D' m P) u
  obtain ⟨⟨q,τ,u,s,k,r⟩,_⟩ := h i
  rw [r] at l
  obtain ⟨e,e'⟩ := flip_density k s
  have x := (flip_rows s (exactSix k)).1
  refine ⟨_,flip_support k s,e,e',x,flip_columns k _,?_⟩
  intro t
  apply l
  rw [testScore_eq,← relative_move g g' b b' hp pl e e' x]
  exact sub_eq_zero.mpr (congrArg log t)

theorem relative_rows_iff (g : DisjointStars D) (g' : DisjointStars D')
    (b : largestBranch D ≤ m) (b' : largestBranch D' ≤ m)
    (hp : 0 < P) (pl : P < 1) :
    (∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R S : (Fin 2 → V) → Prop),
      Paths.density p R = P → Paths.density p S = P → rowMass p R = rowMass p S →
        relativePrice D D' p R = relativePrice D D' p S) ↔
      ∀ j, j ≤ m → 2 ≤ j → ¬FullMixed j P → degreeCount D j = degreeCount D' j := by
  rw [← degreeDistance_iff]
  constructor
  · intro h
    rcases (scoreSize_nn (mobileDelta D D' m P)).eq_or_lt with l|l
    · exact l.symm
    obtain ⟨w,_,e,e',x,_,z⟩ := relative_separation g g' b b' hp pl l
    exact False.elim (z (h _ w _ _ e e' x))
  exact fun z _ _ _ _ _ e e' h => relative_stable g g' b b' hp pl z e e' h
end FormalResearch.Discrete.Paths.Fan
