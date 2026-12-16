import FormalResearch.Discrete.FanMarginSeparation

/-!
# A margin-only approximation is either exact or unbounded

Allow the comparison factor to depend on the fixed leaf count
and on the fixed rational density, not on the number of copies.
A finite factor exists exactly when factor one works.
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


def MarginFactor (d : ℕ) (P K : ℝ) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (R S : (Fin 2 → X) → Prop),
    let p := fun _ : Fin 2 => uniform X
    Paths.density p R = P → Paths.density p S = P →
      rowMass p R = rowMass p S → columnMass p R = columnMass p S →
      ∀ (t : ℕ) (C : ℝ), Atomic (starCopies t d) p S C → Atomic (starCopies t d) p R (K*C)

theorem exact_margin_factor (hp : 0 < P) (pl : P < 1) (f : FullMixed d P) :
    MarginFactor d P 1 := by
  intro X _ _ R S p e e' m _ t C a
  have v : forestSwitch (starCopies t d) P := by
    rintro (j|j) _
    · rwa [copies_active]
    · rename_i h
      simp [copies_dummy] at h
  rw [one_mul]
  exact ((forest_determined_iff (copies_forest t d) hp pl).mpr v X p R S e e' m C).mpr a

theorem finite_margin_factor_iff {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    (∃ K : ℝ, MarginFactor d P K) ↔ FullMixed d P := by
  refine ⟨?_,fun f => ⟨1,exact_margin_factor hp pl f⟩⟩
  rintro ⟨K,h⟩
  by_contra f
  obtain ⟨X,_,_,R,S,e,e',m,n,A,B,a,b,w⟩ := uniform_separation hd hp pl f
  have ap := zero_lt_one.trans_le a
  obtain ⟨t,z⟩ := pow_unbounded_of_one_lt K ((one_lt_div ap).mpr b)
  rw [div_pow,lt_div_iff₀ (pow_pos ap _)] at z
  exact z.not_ge ((w t).2 _ (h X R S e e' m n t _ (w t).1))
end FormalResearch.Discrete.Paths.Fan
