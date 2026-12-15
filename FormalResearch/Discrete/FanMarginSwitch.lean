import FormalResearch.Discrete.FanMarginForest

/-!
# Both marginal degree lists together give the same switch

Below the cutoff, even knowing both priors and both indexed degree
vectors leaves the exact price undetermined. The obstruction uses
two fixed relations on six letters; only the priors vary.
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


def DeterminedByMargins (D : Pattern 2 I E) (P : ℝ) :=
  ∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R S : (Fin 2 → V) → Prop),
    Paths.density p R = P → Paths.density p S = P →
      rowMass p R = rowMass p S → columnMass p R = columnMass p S →
      ∀ C : ℝ, Atomic D p R C ↔ Atomic D p S C

theorem same_margins_gap (h : DisjointStars D) (hi : 2 ≤ (children D i).card)
    (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed (children D i).card P) :
    ∃ p : Fin 2 → Law (Fin 6), ∃ C : ℝ,
      (∀ j v, 0 < (p j).p v) ∧
      Paths.density p (predicateSix blockSix) = P ∧
      Paths.density p (predicateSix spreadSix) = P ∧
      rowMass p (predicateSix blockSix) = rowMass p (predicateSix spreadSix) ∧
      columnMass p (predicateSix blockSix) = columnMass p (predicateSix spreadSix) ∧
      Atomic D p (predicateSix spreadSix) C ∧ ¬Atomic D p (predicateSix blockSix) C := by
  obtain ⟨q,r⟩ := room_exists hi hp pl f
  obtain ⟨τ,g,k⟩ := margin_choice (m:=fun j => (children D j).card) hp hi r
  obtain ⟨u,s⟩ := slots_exist (mul_pos hp r.1) ((mul_lt_of_lt_one_right hp r.2.1).trans pl)
  obtain ⟨C,y,z⟩ := margin_gap h hi pl r g s k
  obtain ⟨e,e',_⟩ := matched_six g s r.2.2.2.2.1
  exact ⟨_,C,margin_support g s,e,e',(equal_rows s _).1,equal_columns g _,y,z⟩

theorem margins_iff_rows (h : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    DeterminedByMargins D P ↔ DeterminedByRows D P := by
  constructor
  · intro l
    apply (forest_determined_iff h hp pl).mpr
    intro i hi
    by_contra v
    obtain ⟨p,C,_,a,b,e,t,y,n⟩ := same_margins_gap h hi hp pl v
    exact n ((l _ p _ _ a b e t C).mpr y)
  exact fun l _ _ _ _ _ e e' r _ => l _ _ _ _ e e' r

theorem margin_density_switch (h : DisjointStars D) (hd : 2 ≤ largestBranch D) :
    let d := largestBranch D
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ overlapProfile d v = 1 ∧
      (d-1:ℝ)/d < 1/(1+v) ∧ 1/(1+v) < (d:ℝ)/(d+1) ∧
      ∀ P : ℝ, 0 < P → P < 1 → (DeterminedByMargins D P ↔ 1/(1+v) ≤ P) := by
  obtain ⟨v,a,b,e,s,t,k⟩ := forest_density_switch h hd
  exact ⟨v,a,b,e,s,t,fun P hp pl => (margins_iff_rows h hp pl).trans (k P hp pl)⟩
end FormalResearch.Discrete.Paths.Fan
