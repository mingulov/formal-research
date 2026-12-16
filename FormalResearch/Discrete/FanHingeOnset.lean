import FormalResearch.Discrete.FanHingeProfile

/-!
# Specializing at the first reading threshold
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

def hingeOnset (a b d : ℕ) :=
  max (mesaL b) (mesaB b d * exp ((1/2)^a * hingeGap b d 2))

theorem hinge_two (a : ℕ) : hingeBeta a 2=1-(1/2)^a := by
  let m : ℕ := 2^a-1
  have k : m+1=2^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have h := cusp_power a k
  change (m:ℝ)*2/(2+m*2)=_
  rw [div_eq_iff (by positivity)]
  linarith only [h]

theorem hinge_onset_rate (a : ℕ) (w : 1 ≤ b) (k : 1 ≤ d)
    (g : q=hingeGap b d 2) (l : q^2 ≤ d) :
    mesaB b d * exp ((1/2)^a*q) ≤ mesaT a b d ∧
      mesaT a b d ≤ exp 1 * (mesaB b d * exp ((1/2)^a*q)) := by
  have p := (mesa_data a w k).2.1
  have i := hinge_profile a w k (by norm_num : (0:ℝ)<2) g l
  have j : (2:ℝ)^d=mesaB b d*exp q := hinge_center p (by norm_num : (0:ℝ)<2) g
  rw [show cliffBase a 2 = 2 by simp [cliffBase],hinge_two,j,mul_assoc,← exp_add,
    show q+ -(1-(1/2:ℝ)^a)*q=(1/2:ℝ)^a*q by ring] at i
  exact i

theorem hinge_exp_width (p : 0 < B) (j : L=B*d) (k : 1 ≤ d)
    (g : q=d*log 2-log B) (l : q^2 ≤ d) :
    L ≤ (2*exp 2)^d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast k
  have n : -q ≤ d := by nlinarith only [l,h]
  apply (log_le_log_iff (by rw [j];positivity) (by positivity)).mp
  rw [j,log_mul p.ne' (by positivity),log_pow,
    log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [g,n,log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))]

end FormalResearch.Discrete.Paths.Fan
