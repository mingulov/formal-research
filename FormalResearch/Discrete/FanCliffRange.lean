import FormalResearch.Discrete.FanCliffRoot

/-!
# Exact saturation and the strict intermediate interval
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

theorem cliff_saturation (v : 2 ≤ a) (p : 1 < x)
    (n : 1 < y) (e : y^a=cliffBase a y) :
    cliffExponent a (1/log x)=a ↔ x ≤ y := by
  rw [cliff_full_iff v p]
  constructor
  · intro t
    by_contra! g
    linarith only [t,e,cliff_growth v n.le g]
  intro t
  rcases t.eq_or_lt with j|j
  · rw [j,e]
  linarith only [e,cliff_growth v p.le j]

theorem cliff_strict (v : 2 ≤ a) (p : 1 < x)
    (n : 1 < y) (e : y^a=cliffBase a y) (h : y < x) (j : x < 2) :
    1 < log (cliffBase a x)/log x ∧ log (cliffBase a x)/log x < a ∧
      cliffExponent a (1/log x)=log (cliffBase a x)/log x := by
  have t := (cliff_one_iff v p).not.mpr (not_le.mpr j)
  have w := (cliff_saturation v p n e).not.mpr (not_le.mpr h)
  rw [cliffExponent,cliff_parameter a p] at t w ⊢
  have k : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have r : 1 < log (cliffBase a x)/log x := by
    by_contra! g
    exact t (by rw [max_eq_left g,min_eq_right k])
  rw [max_eq_right r.le] at w ⊢
  have q : log (cliffBase a x)/log x < a := by
    by_contra! g
    exact w (min_eq_left g)
  exact ⟨r,q,min_eq_right q.le⟩

end FormalResearch.Discrete.Paths.Fan
