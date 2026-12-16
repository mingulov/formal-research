import FormalResearch.Discrete.FanPadCoupling

/-!
# Only a thin frame can change the logarithmic price

Pull back to the coupling alphabet. A different relation value
requires at least one endpoint outside the core.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


theorem coupled_error [Nonempty X] (R : (Fin 2 → X) → Prop)
    (M : Finset ((X ⊕ Y) × (X ⊕ Y))) :
    Paths.density (uniformPair (Coupled X Y))
      (fun z => R (act (fun _ => oldLetter) z) ∧ ¬framed M R (act (fun _ => Prod.fst) z)) ≤
      2*((Fintype.card Y:ℝ) / Fintype.card (X ⊕ Y)) := by
  let β := uniform (Coupled X Y)
  rw [← row_mean,← added_mass X Y,two_mul]
  change β.av _ ≤ β.mass addedLetter + β.mass addedLetter
  conv_rhs => rhs; rw [← β.av_const (β.mass addedLetter)]
  conv_rhs => lhs; rw [Law.mass]
  rw [← Law.av_add]
  apply av_support_le
  intro x _
  by_cases h : addedLetter x
  · rw [if_pos h]
    exact (β.mass_one _).trans (le_add_of_nonneg_right (β.mass_nonneg _))
  rw [if_neg h,zero_add]
  apply β.mass_le
  intro y t
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  cases x with
  | inr _ => exact False.elim (h trivial)
  | inl x =>
    cases y with
    | inr _ => trivial
    | inl y =>
      have k : act (fun _ => oldLetter) (sides ((Sum.inl x,i) : Coupled X Y)
          ((Sum.inl y,j) : Coupled X Y)) = sides x y := by funext l; fin_cases l <;> rfl
      obtain ⟨r,s⟩ := t
      change R (act _ _) at r
      rw [k] at r
      exact False.elim (s r)
end FormalResearch.Discrete.Paths.Fan
