import FormalResearch.Discrete.FanFlipUnit

/-!
# Rational realization at the prescribed density

Clear denominators only after the perturbation, keeping both
the target density and the exact unit budget.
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


theorem exact_six_rational {P q τ u : ℚ}
    (g : FlipRoom P ((P:ℝ)*q) (exactHigh d P q τ u) τ u) (s : SlotRoom ((P:ℝ)*q) u) :
    ∀ j, RationalLaw (sides (exactSix g) (lateSix s) j) := by
  let a := P*(1-q^d)-2*τ*(q^d-((P*q-u)/P)^d)
  let w := (a+(1-a)*(P*q)-P)/(P*q-u)
  have f : (a:ℝ) = exactHigh d P q τ u := by
    unfold a exactHigh unitTop escapeWeight
    push_cast
    rfl
  have k : (w:ℝ) = splitTiny P ((P:ℝ)*q) (exactHigh d P q τ u) u := by
    unfold w splitTiny
    push_cast
    rw [f]
  intro j i
  fin_cases j
  · change ∃ t : ℚ, (t:ℝ) = (lateSix s).p i
    fin_cases i
    · exact ⟨P*q-2*u,by push_cast; rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨1-P*q-2*u,by push_cast; rfl⟩
  change ∃ t : ℚ, (t:ℝ) = (exactSix g).p i
  fin_cases i
  · exact ⟨a,f⟩
  · exact ⟨P,rfl⟩
  · exact ⟨τ,rfl⟩
  · exact ⟨τ,rfl⟩
  · exact ⟨1-a-P-2*τ-w,by push_cast;rw [f,k];rfl⟩
  · exact ⟨w,k⟩

def UnitChange (D : Pattern 2 I E) (p : Fin 2 → Law V) (P : ℝ)
    (R S : (Fin 2 → V) → Prop) :=
  Paths.density p R = P ∧ Paths.density p S = P ∧ rowMass p R = rowMass p S ∧
    columnMass p R = columnMass p S ∧ Atomic D p S 1 ∧ ¬Atomic D p R 1

theorem flip_witness (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (pl : P < 1)
    (f : ¬FullMixed J.card P) (l : FlipWindow J.card P q) (s : SlotRoom (P*q) u)
    (g : FlipRoom P (P*q) (exactHigh J.card P q τ u) τ u)
    (n : InternalSpare J.card P q (exactHigh J.card P q τ u) τ) :
    UnitChange D (sides (exactSix g) (lateSix s)) P
      (predicateSix (trimSix blockSix)) (predicateSix (trimSix spreadSix)) := by
  obtain ⟨e,e'⟩ := flip_density g s
  refine ⟨e,e',(flip_rows s _).1,flip_columns g _,?_,flip_no_unit r hd g s⟩
  have h := star_prepaid r g.1.1 pl zero_lt_one e' (flip_prepaid hd pl f l g s rfl n)
  rwa [inv_one] at h
end FormalResearch.Discrete.Paths.Fan
