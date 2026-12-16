import FormalResearch.Discrete.FanPrimeValue

/-!
# One fixed-margin contrast reads every branching count

The same two relations work simultaneously for all disjoint
stars. Equality of exact ratios is equivalent to equality of
the entire branching profile, with no bound on either input.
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



def ratioTable (f : Fin 2 → Fin 96 → Fin 4) (δ : Bool) (z : Fin 2 → Fin 96) :=
  ratioRule δ (act f z)

theorem ratio_uniform {f : Fin 2 → Fin 96 → Fin 4}
    (h : (fun j => (uniform (Fin 96)).map (f j)) = ratioLaws)
    (δ : Bool) (D : Pattern 2 I E) :
    pointPrice D (uniformPair (Fin 96)) (ratioTable f δ) = pointPrice D ratioLaws (ratioRule δ) := by
  have e : (fun j => (uniformPair (Fin 96) j).map (f j)) = ratioLaws := h
  have t : 0 < Paths.density (fun j => (uniformPair (Fin 96) j).map (f j)) (ratioRule δ) := by
    rw [e,ratio_density]; norm_num
  unfold pointPrice
  congr 1
  ext C
  have a := clone_iff (A:=D) (C:=C) (uniformPair (Fin 96)) f (ratioRule δ) t
  rw [e] at a
  exact a

theorem contrast_decodes :
    ∃ R S : (Fin 2 → Fin 96) → Prop, let p := uniformPair (Fin 96)
    Paths.density p R = 3/16 ∧ Paths.density p S = 3/16 ∧
    rowMass p R = rowMass p S ∧ columnMass p R = columnMass p S ∧
    ∀ {I E I' E' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
      (D : Pattern 2 I E) (D' : Pattern 2 I' E'),
      DisjointStars D → DisjointStars D' →
      (pointPrice D p R / pointPrice D p S = pointPrice D' p R / pointPrice D' p S ↔
        ∀ j, 2 ≤ j → degreeCount D j = degreeCount D' j) := by
  obtain ⟨f,h⟩ := fixed_grid_pair ratio_mesh
  let p := uniformPair (Fin 96)
  have e : (fun j => (p j).map (f j)) = ratioLaws := h
  have g (δ : Bool) : Paths.density p (ratioTable f δ) = 3/16 := by
    unfold ratioTable
    rw [coarse_density,e,ratio_density]
  refine ⟨ratioTable f false,ratioTable f true,g false,g true,?_,?_,?_⟩
  · funext i
    change rowMass p (fun z => ratioRule false (act f z)) i =
      rowMass p (fun z => ratioRule true (act f z)) i
    rw [cloned_row,cloned_row,e,ratio_rows,ratio_rows]
  · funext i
    change columnMass p (fun z => ratioRule false (act f z)) i =
      columnMass p (fun z => ratioRule true (act f z)) i
    rw [cloned_column,cloned_column,e,ratio_columns]
  intro I E I' E' _ _ _ _ D D' u v
  let m := max (largestBranch D) (largestBranch D')
  have a : largestBranch D ≤ m := le_max_left _ _
  have b : largestBranch D' ≤ m := le_max_right _ _
  rw [ratio_uniform h,ratio_uniform h,ratio_uniform h,ratio_uniform h,
    ratio_profile u a,ratio_profile v b,reading_histogram a b contrast_ladder]
end FormalResearch.Discrete.Paths.Fan
