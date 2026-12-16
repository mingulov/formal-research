import FormalResearch.Discrete.FanHingeShape

/-!
# The binary cap and the excess term near saturation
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

def hingeDelta (a : ℕ) (y : ℝ) := log 2-(a:ℝ)*log y
def hingeSlack (a : ℕ) (y : ℝ) := exp (1/(4*hingeDelta a y))
def hingeDown (a : ℕ) (y : ℝ) := 2^a*hingeSlack a y

theorem hinge_ceiling (p : 0 < y) (n : 0 < B)
    (g : q=d*log y-log B) (l : q^2 ≤ d) (j : 0 < hingeDelta a y) :
    B^a * exp (hingeGamma a y*q) ≤ hingeSlack a y * 2^d := by
  have t := hinge_square l j
  obtain ⟨i,r⟩ := hinge_beta a p
  have k : -(hingeBeta a y*q) ≤ |q| := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs q) i,
      mul_le_mul_of_nonneg_right r (abs_nonneg q)]
  unfold hingeSlack
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,log_mul (exp_pos _).ne'
    (by positivity),log_exp,log_pow]
  unfold hingeGamma
  unfold hingeDelta at t ⊢
  linarith only [t,k,congrArg (fun z => (a:ℝ)*z) g]

theorem hinge_lift (v : 2 ≤ a) (p : 0 < y)
    (n : 0 < B) (h : H=mesaRise a B T)
    (r : B^a*exp (hingeGamma a y*q) ≤ T) :
    B^a*hingeShape a (hingeGamma a y) q ≤ (B*H)^a := by
  have t := (show 0 < B^a*exp (hingeGamma a y*q) by positivity).trans_le r
  have i := (mesa_rise h n t).1
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_pos n _).le
  obtain ⟨_,j,_,_⟩ := hinge_gamma v p
  unfold hingeShape
  rcases le_or_gt q 0 with l|l
  · rw [if_pos l]
    exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans j) l)).trans
      (one_le_pow₀ i)
  rw [if_neg l.not_ge]
  have k := (le_div_iff₀' (pow_pos n a)).mpr r
  have f := log_le_log (exp_pos _) k
  rw [log_exp] at f
  rw [h,mesaRise]
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    ((le_mul_of_one_le_left l.le j).trans (f.trans (le_max_right _ _)))) _

end FormalResearch.Discrete.Paths.Fan
