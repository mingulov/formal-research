import FormalResearch.Discrete.FanPrimeProfile

/-!
# A single binary OR price determines every branching count

For disjoint stars there is no degree cutoff or bound on
the multiplicities. Equality of exact prices at the uniform
2 × 2 OR table is equivalent to equality of all branching
counts, regardless of isolates and degree-one centers.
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


theorem probe_priors :
    (uniform Bool).p true = universalShare (3/4) (2/3) ∧
    (uniform Bool).p true = 3/4*(2/3) := by
  norm_num [uniform,universalShare]

theorem probe_density : Paths.density (uniformPair Bool) binary = 3/4 := by
  have t := bool_density probe_priors.1 probe_priors.2 (by norm_num [universalShare])
  have e : sides (uniform Bool) (uniform Bool) = uniformPair Bool := by
    funext j
    fin_cases j <;> rfl
  rwa [e] at t

theorem probe_retention (h : 2 ≤ d) :
    orValue d (3/4) (2/3) = 2/3*(1+(2/3)^d) := by
  have a : (2/3:ℝ)^d ≤ (2/3:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have b : 0 ≤ (2/3:ℝ)^d := by positivity
  have t : universalShare (3/4) (2/3) = 1/2 := by norm_num [universalShare]
  rw [orValue,if_pos h,orCost]
  simp only [t]
  rw [min_eq_right (by linarith : (1-1/2)/(3/4)*(2/3:ℝ)^d ≤ (2/3)^d),min_eq_right]
  · ring
  linarith

theorem probe_star (h : 2 ≤ d) :
    pointPrice (starCopies 1 d) (uniformPair Bool) binary = (forkNum d:ℝ)/forkDen d := by
  have e : sides (uniform Bool) (uniform Bool) = uniformPair Bool := by
    funext j
    fin_cases j <;> rfl
  have g : pointPrice (starCopies 1 d) (sides (uniform Bool) (uniform Bool)) binary =
      (forestValue (starCopies 1 d) (3/4) (2/3))⁻¹ :=
    pointPrice_eq (fun _ => forest_binary_iff (copies_forest _ _) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) probe_priors.1 probe_priors.2 (by rw [e]; exact probe_density))
  rw [e] at g
  rw [g,forestValue,Fintype.prod_sum_type]
  have k : orValue 0 (3/4) (2/3) = 1 := by simp [orValue]
  simp only [copies_active,copies_dummy,card_empty,k,prod_const_one,mul_one,
    prod_const,card_univ,Fintype.card_fin,pow_one,probe_retention h]
  unfold forkNum forkDen plusTerm
  push_cast
  rw [div_pow,pow_succ]
  field_simp

theorem binary_profile (g : DisjointStars D) (b : largestBranch D ≤ m) :
    pointPrice D (uniformPair Bool) binary = exactReading forkNum forkDen (degreeCount D) (m+1) :=
  price_profile g b (by norm_num) (by norm_num) probe_density (fun _ => probe_star)

theorem binary_decodes (g : DisjointStars D) (g' : DisjointStars D') :
    pointPrice D (uniformPair Bool) binary = pointPrice D' (uniformPair Bool) binary ↔
      ∀ j, 2 ≤ j → degreeCount D j = degreeCount D' j := by
  let m := max (largestBranch D) (largestBranch D')
  have u : largestBranch D ≤ m := le_max_left _ _
  have v : largestBranch D' ≤ m := le_max_right _ _
  rw [binary_profile g u,binary_profile g' v,reading_histogram u v fork_ladder]
end FormalResearch.Discrete.Paths.Fan
