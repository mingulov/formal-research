import FormalResearch.Discrete.FanDriftCount

/-!
# Locating the scaled gap in the finite windows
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

theorem drift_shift (w : 1 ≤ b) (k : 1 ≤ d) (i : 1 ≤ log (b:ℝ))
    (_p : 1 ≤ K) (l : |log d-log (log b)| ≤ 1+|log (log y)|)
    (h : |d*log y-(log b+ν*log (log b))| ≤ K) (e : C=K+2+|log (log y)|) :
    |log (mesaB b d)-(log b-2*log (log b))| ≤ C ∧
    |hingeGap b d y-(ν+2)*log (log b)| ≤ C := by
  have u := (drift_index w i)
  have j : (0:ℝ)<d := by exact_mod_cast k
  have z := zero_lt_one.trans_le (mesa_data 2 w k).1
  obtain ⟨a,b'⟩ := abs_le.mp h
  obtain ⟨f,g⟩ := abs_le.mp l
  obtain ⟨r,t⟩ := abs_le.mp u
  rw [hingeGap,mesaB,log_div z.ne' j.ne']
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [e,a,b',f,g,r,t]

theorem drift_square (p : 1 < y) (l : 1 ≤ s)
    (i : x ≤ 2*d*log y) (h : |q-(ν+2)*s| ≤ C)
    (c : 1 ≤ C) (u : (2*log y*(C+|ν+2|)^2)*s^2 ≤ x) : q^2 ≤ d := by
  have yp := log_pos p
  have k : |q| ≤ (C+|ν+2|)*s := by
    have n := abs_sub_abs_le_abs_sub q ((ν+2)*s)
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans l)] at n
    linarith only [n,h,mul_le_mul_of_nonneg_left l (zero_le_one.trans c)]
  have m := pow_le_pow_left₀ (abs_nonneg q) k 2
  rw [sq_abs,mul_pow] at m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*log y)
  linarith only [i,u,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*log y)]

end FormalResearch.Discrete.Paths.Fan
