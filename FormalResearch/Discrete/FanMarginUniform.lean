import FormalResearch.Discrete.FanMarginClone

/-!
# The unweighted switch for exact finite matrix densities

When both alphabets are the same size, every feasible density is
rational. For each such density the threshold remains unchanged,
even with both row counts and column counts supplied.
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


def UniformMargins (D : Pattern 2 I E) (P : ℝ) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (R S : (Fin 2 → X) → Prop),
    ¬SeparatedMargins D (fun _ => uniform X) P R S

theorem uniform_rational [Nonempty X] (R : (Fin 2 → X) → Prop) :
    ∃ t : ℚ, (t:ℝ) = Paths.density (fun _ => uniform X) R := by
  rw [Paths.density,block_uniform,mass_uniform]
  exact ⟨(Fintype.card {x // R x}:ℚ)/Fintype.card (Fin 2 → X),by push_cast; rfl⟩

theorem uniform_margins_iff {P : ℚ} (h : DisjointStars D) (hp : 0 < (P:ℝ))
    (pl : (P:ℝ) < 1) : UniformMargins D P ↔ forestSwitch D P := by
  constructor
  · intro l i hi
    by_contra v
    obtain ⟨X,_,_,R,S,t⟩ := uniform_test_gap h hi hp pl v
    exact l X R S t
  rintro f X _ _ R S ⟨e,e',r,_,C,a,b⟩
  exact b (((forest_determined_iff h hp pl).mpr f X _ R S e e' r C).mpr a)

theorem uniform_margin_density_switch (h : DisjointStars D) (hd : 2 ≤ largestBranch D) :
    let d := largestBranch D
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ overlapProfile d v = 1 ∧
      (d-1:ℝ)/d < 1/(1+v) ∧ 1/(1+v) < (d:ℝ)/(d+1) ∧
      ∀ P : ℚ, 0 < (P:ℝ) → (P:ℝ) < 1 → (UniformMargins D P ↔ 1/(1+v) ≤ (P:ℝ)) := by
  obtain ⟨v,⟨a,b,e⟩,_⟩ := unique_overlap_root hd
  obtain ⟨s,t,k⟩ := overlap_threshold hd a b e
  exact ⟨v,a,b,e,s,t,fun P hp pl => (uniform_margins_iff h hp pl).trans
    ((max_switch D hd hp pl).trans (k P hp pl))⟩
end FormalResearch.Discrete.Paths.Fan
