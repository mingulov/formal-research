import FormalResearch.Discrete.FanHingeOnsetRight

/-!
# Second critical profile on both sides of the root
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

def hingeGamma (a : ℕ) (y : ℝ) := (a:ℝ)-hingeBeta a y

def hingeShape (a : ℕ) (γ q : ℝ) :=
  if q ≤ 0 then exp (γ*q) else (1+q)^a

def hingePeak (a b d : ℕ) (y : ℝ) :=
  (mesaB b d)^a * hingeShape a (hingeGamma a y) (hingeGap b d y)

theorem hinge_gamma (v : 2 ≤ a) (p : 0 < y) :
    2 ≤ (a:ℝ) ∧ 1 ≤ hingeGamma a y ∧ hingeGamma a y ≤ a ∧
      (a:ℝ)/2 ≤ hingeGamma a y := by
  have n : (2:ℝ) ≤ a := by exact_mod_cast v
  obtain ⟨i,j⟩ := hinge_beta a p
  unfold hingeGamma
  exact ⟨n,by linarith only [n,j],by linarith only [i],by linarith only [n,j]⟩

theorem hinge_peak_rate (w : 1 ≤ b) (k : 1 ≤ d)
    (p : 0 < y) (i : y^a=cliffBase a y) (g : q=hingeGap b d y) (l : q^2 ≤ d) :
    mesaB b d^a * exp (hingeGamma a y*q) ≤ mesaT a b d ∧
      mesaT a b d ≤ exp 1*(mesaB b d^a * exp (hingeGamma a y*q)) := by
  have j := hinge_profile a w k p g l
  have t := hinge_center (mesa_data a w k).2.1 p g
  rw [← i,← pow_mul,mul_comm a d,pow_mul,t,mul_pow,← exp_nat_mul,
    mul_assoc,← exp_add,show a*q+ -hingeBeta a y*q=hingeGamma a y*q by
      unfold hingeGamma;ring] at j
  exact j

theorem hinge_distance (v : 2 ≤ a) (p : 1 < y) (n : y < 2)
    (i : y^a=cliffBase a y) : 0 < log 2-(a:ℝ)*log y := by
  have q := zero_lt_one.trans p
  rw [← log_pow,i,sub_pos,log_lt_log_iff (cliff_base a q).1 (by norm_num)]
  have l : (1/2:ℝ)^a < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (show a ≠ 0 by omega)
  unfold cliffBase
  linarith only [mul_lt_mul_of_pos_right l (sub_pos.mpr n)]

end FormalResearch.Discrete.Paths.Fan
