import FormalResearch.Discrete.FanTensorGap

/-!
# Exact row-determinacy switch for disjoint star forests

If even one degree fails the test, the very same two full-support
four-letter priors and identical ordered row masses can permit or
forbid a fixed cap depending on overlaps.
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

theorem forest_same_rows_gap (h : DisjointStars D) (hd : 2 ≤ (children D i).card) (hp : 0 < P) (pl : P < 1)
    (f : ¬FullMixed (children D i).card P) :
    ∃ p : Fin 2 → Law (Fin 4), ∃ C : ℝ,
      (∀ j v, 0 < (p j).p v) ∧
      Paths.density p (predicateFour aligned) = P ∧
      Paths.density p (predicateFour crossed) = P ∧
      rowMass p (predicateFour aligned) = rowMass p (predicateFour crossed) ∧
      Atomic D p (predicateFour crossed) C ∧ ¬Atomic D p (predicateFour aligned) C := by
  obtain ⟨q,g⟩ := room_exists hd hp pl f
  let β := lateFour hp pl g.1 g.2.1
  let p := sides (earlyFour hp g) β
  obtain ⟨s,t,n⟩ := late_prob hp pl g.1 g.2.1
  have z : rowMass p (predicateFour aligned) = rowMass p (predicateFour crossed) := by
    funext j
    exact (rows_four β s t j).1.trans (rows_four β s t j).2.symm
  obtain ⟨e,b⟩ := aligned_forest h hp pl g s
  have v : Paths.density p (predicateFour crossed) = P := by
    rw [← row_mean]
    change (p 1).av (rowMass p (predicateFour crossed)) = P
    rw [← z]
    exact (row_mean p _).trans e
  obtain ⟨c,u,l⟩ := crossing_gain h hd hp pl g s t n v
  refine ⟨p,c,?_,e,v,z,u,fun k => l.not_ge (b c k)⟩
  intro j x
  fin_cases j
  · exact late_full hp pl g.1 g.2.1 _
  · exact early_full hp g _

theorem forest_determined_iff (g : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    DeterminedByRows D P ↔ forestSwitch D P := by
  constructor
  · intro h i hi
    by_contra v
    obtain ⟨p,C,_,a,b,e,t,n⟩ := forest_same_rows_gap g hi hp pl v
    exact n ((h _ p _ _ a b e C).mpr t)
  intro f V _ p R S a b e C
  rw [forest_by_rows g hp pl f a,forest_by_rows g hp pl f b]
  simp only [rowFactor,rowValue,e]
end FormalResearch.Discrete.Paths.Fan
