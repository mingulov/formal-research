import FormalResearch.Discrete.FanDriftScale

/-!
# Bounded shifts eventually lie in the quadratic window
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}
variable {ν ρ ζ σ : ℝ}

theorem drift_window (w : Tendsto bs atTop atTop) (p : 1 < y) (h : driftAim bs ds y ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, Drift (bs n) (ds n) y ν C := by
  obtain ⟨K,m,t⟩ := h
  let C := K+2+|log (log y)|
  have c : 1 ≤ C := by unfold C;linarith only [m,abs_nonneg (log (log y))]
  have yp := log_pos p
  have l := cliff_log w
  have u := zero_lt_one.trans_le m
  have z := zero_lt_one.trans_le c
  refine ⟨C,c,?_⟩
  filter_upwards [w.eventually_ge_atTop 1,l.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp l).eventually_ge_atTop 1,t,
    l.eventually (drift_small (by positivity : 0 < 2*(K+|ν|))),
    l.eventually (drift_small (by positivity : 0 < 2*log y*(C+|ν+2|)^2))]
    with n b i j o r s
  obtain ⟨k,y0,y1⟩ := drift_copies p m j i o r
  have d := drift_copy_log p i k y0 y1
  obtain ⟨f,g⟩ := drift_shift b k i m d o (C:=C) rfl
  exact ⟨k,b,i,j,(drift_index b i).trans c,f,g,drift_square p j y0 g c s⟩

end FormalResearch.Discrete.Paths.Fan
