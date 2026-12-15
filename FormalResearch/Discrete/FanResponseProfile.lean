import FormalResearch.Discrete.FanResponseBasis

/-!
# A switch measurement of one forest

The output is the normalized log-price change of that
forest. Each chosen pair works simultaneously for every
pattern satisfying the degree and disjointness assumptions.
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


variable {v q₀ : Mobile m P → ℝ} {M₀ : Finset (Mobile m P → ℝ)}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}


def mobileProfile (D : Pattern 2 I E) (m : ℕ) (P : ℝ) (i : Mobile m P) :=
  (degreeCount D i.val : ℝ)

theorem readout_profile (g : DisjointStars D) (b : largestBranch D ≤ m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (e' : Paths.density p R' = P)
    (h : rowMass p R = rowMass p R') (k : ℕ) :
    readout (mobileProfile D m P) (switchRow m P k p R R') =
      (log (pointPrice D p R) - log (pointPrice D p R')) * (Fintype.card V:ℝ)^2 / k := by
  rw [readout_score,forest_price g b hp pl e,forest_price g b hp pl e',log_exp,log_exp]
  have x := mobile_change m hp pl e e' h (fun j => (degreeCount D j:ℝ))
  simp only [mul_sub,sum_sub_distrib] at x
  unfold mobileProfile
  rw [x]

theorem legal_profile (hp : 0 < P) (pl : P < 1) (u : LegalRow n k q₀) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
      let p := uniformPair X
      Fintype.card X = n ∧ SwitchBudget k R S ∧ (k = 1 → OneSwitch R S) ∧
      ActiveLetters p R ∧ Paths.density p R = P ∧
      ∀ (I E : Type) [Fintype I] [DecidableEq I] (D : Pattern 2 I E),
        DisjointStars D → largestBranch D ≤ m →
        readout (mobileProfile D m P) q₀ =
          (log (pointPrice D p R) - log (pointPrice D p S)) * (n:ℝ)^2 / k := by
  obtain ⟨X,_,_,R,S,t,o,i,y,e,rfl⟩ := u
  refine ⟨X,inferInstance,inferInstance,R,S,t,o,i,y,e,?_⟩
  intro I E _ _ D g b
  rw [readout_profile g b hp pl e (o.margins.2.2.symm.trans e) o.margins.1,t]
end FormalResearch.Discrete.Paths.Fan
