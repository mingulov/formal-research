import FormalResearch.Discrete.FanGameSquare

/-!
# Exact uniform-prior witnesses for all rational subcritical densities
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n copies : ι → ℕ}

def gameMatrices (m n copies : ι → ℕ) (P : ℝ) :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ k, ∀ {V : Type} [Fintype V] [Nonempty V],
    Fintype.card V ≤ M → ∀ R, Paths.density (gamePrior V) R = P →
      Atomic (clusterPattern (copies k) (m k) (n k)) (gamePrior V) R C

def gameProducts (m n copies : ι → ℕ) (P : ℝ) :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ k, ∀ {V : Type} [Fintype V] [Nonempty V],
    Fintype.card V ≤ M → ∀ R, Paths.density (gamePrior V) R = P →
      Spread (clusterPattern (copies k) (m k) (n k)) (gamePrior V) R C

/-- The bound can depend on the chosen short width. -/
def gameMatrixRates (m n copies : ι → ℕ) (P : ℝ) :=
  ∀ a : ℕ, 2*P-1 < P*P^(a+1) → ∃ t : ℕ, ∀ k, m k = a → min (copies k) (n k) ≤ t

theorem game_square_witness {ρ : ℚ} (hp : 0 < (ρ:ℝ)) (pl : (ρ:ℝ) < 1)
    (na : 1 ≤ a) (low : 2*(ρ:ℝ)-1 < (ρ:ℝ)*(ρ:ℝ)^a) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R : (Fin 2 → X) → Prop) (K : ℝ),
      Paths.density (gamePrior X) R = ρ ∧ 1 < K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
        (U W J : Finset I) (i j : I) (C : ℝ), ClusterRows A U W J i j →
          U.card = a → Atomic A (gamePrior X) R C →
            K^min J.card (W.card-1) ≤ (Fintype.card X:ℝ)^2*C := by
  obtain ⟨V,_,p,R,e,b,f⟩ := game_target hp pl na low
  obtain ⟨X,_,_,g,v⟩ := clone_pair (f ρ rfl)
  subst p
  let S := fun z => R (act g z)
  have t : Paths.density (gamePrior X) S = ρ := (coarse_density _ _ _).trans e
  have n : ¬ gameFree (gamePrior X) S ρ a := by
    rintro ⟨x,y,h,i,j,k,l⟩
    apply b
    refine ⟨g 1 x,g 0 y,?_,Law.map_pos _ _ _ i,Law.map_pos _ _ _ j,?_,?_⟩
    · have d : act g (sides x y) = sides (g 1 x) (g 0 y) := by
        funext a; fin_cases a <;> rfl
      exact d ▸ h
    · exact k.trans_eq (cloned_row (gamePrior X) g R x)
    exact l.trans_eq (cloned_column (gamePrior X) g R y)
  obtain ⟨K,c,h⟩ := game_unbounded hp t n
  exact ⟨X,inferInstance,inferInstance,S,K,t,c,h⟩

theorem game_matrix_required {ρ : ℚ} (hp : 0 < (ρ:ℝ)) (pl : (ρ:ℝ) < 1)
    (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (h : gameMatrices m n copies ρ) : gameMatrixRates m n copies ρ := by
  intro a low
  obtain ⟨X,_,_,R,K,e,y,z⟩ := game_square_witness hp pl (Nat.succ_pos a) low
  obtain ⟨C,c⟩ := h (Fintype.card X)
  obtain ⟨r,v⟩ := pow_unbounded_of_one_lt ((Fintype.card X:ℝ)^2*C) y
  refine ⟨r,?_⟩
  intro k j
  obtain ⟨d,u,o⟩ := cluster_sizes (copies k) (m k) (n k)
  have i := z _ _ _ _ _ _ C (cluster_shape (hd k) (s k)) (by omega) (c k le_rfl R e)
  rw [d,o,Nat.add_sub_cancel] at i
  exact le_of_not_gt fun b => v.not_ge ((pow_le_pow_right₀ y.le b.le).trans i)

end FormalResearch.Discrete.Paths.Fan
