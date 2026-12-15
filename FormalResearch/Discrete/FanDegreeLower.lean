import FormalResearch.Discrete.FanDegreeWeighted

/-!
# Sharp sensitivity of arbitrary forest ratios

The constants and matrix-size cutoff work simultaneously for
all forests of bounded degree, regardless of component counts.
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


theorem relative_switch_lower {P : ℚ} (m : ℕ) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 →
      ∀ (I E I' E' : Type) [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
        (D : Pattern 2 I E) (D' : Pattern 2 I' E'),
      DisjointStars D → DisjointStars D' → largestBranch D ≤ m → largestBranch D' ≤ m →
      0 < degreeDistance D D' m P →
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
        let p := uniformPair X
        Fintype.card X = n ∧ SwitchBudget k R S ∧ (k = 1 → OneSwitch R S) ∧
        ActiveLetters p R ∧ Paths.density p R = (P:ℝ) ∧
        c * degreeDistance D D' m P * k / (n:ℝ)^2 ≤
          |log (relativePrice D D' p R) - log (relativePrice D D' p S)| := by
  obtain ⟨c,t,h⟩ := score_lower m hp pl
  refine ⟨c,t,?_⟩
  filter_upwards [h] with n a
  intro b k w f I E I' E' _ _ _ _ D D' g g' x x' u
  obtain ⟨X,_,_,R,S,y,o,l,h',e,p⟩ := a b k w f (mobileDelta D D' m P) u
  refine ⟨X,inferInstance,inferInstance,R,S,y,o,l,h',e,?_⟩
  rw [relative_move g g' x x' hp pl e (o.margins.2.2.symm.trans e) o.margins.1]
  exact p
end FormalResearch.Discrete.Paths.Fan
