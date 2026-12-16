import FormalResearch.Discrete.FanCliffInfinity

/-!
# Comparing the exponent with both saturated values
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

def cliffBase (a : ℕ) (x : ℝ) := x+(1/2)^a*(2-x)

theorem cliff_base (a : ℕ) (p : 0 < x) :
    0 < cliffBase a x ∧
      cliffBase a x=(1/2)^a*(2+((2^a-1:ℕ):ℝ)*x) := by
  have h : (2^a-1)+1=(2:ℕ)^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have v := cusp_power _ h
  have e : cliffBase a x=(1/2)^a*(2+((2^a-1:ℕ):ℝ)*x) := by
    unfold cliffBase
    linarith only [congrArg (fun z => z*x) v]
  exact ⟨by rw [e];positivity,e⟩

theorem cliff_parameter (a : ℕ) (p : 1 < x) :
    cliffSlope a (1/log x)=log (cliffBase a x)/log x := by
  have n := zero_lt_one.trans p
  rw [cliffSlope,show (1:ℝ)/(1/log x)=log x by simp,exp_log n,(cliff_base a n).2,
    one_div (log x),div_eq_inv_mul _ (log x)]

theorem cliff_one_iff (v : 2 ≤ a) (p : 1 < x) :
    cliffExponent a (1/log x)=1 ↔ 2 ≤ x := by
  have h : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have n := zero_lt_one.trans p
  have b := (cliff_base a n).1
  have z : 1 ≤ cliffExponent a (1/log x) := le_min h.le (le_max_left _ _)
  rw [le_antisymm_iff,and_iff_left z,cliffExponent,min_le_iff,max_le_iff,cliff_parameter a p,
    div_le_iff₀ (log_pos p),one_mul,log_le_log_iff b n]
  simp only [not_le.mpr h, false_or, le_refl, true_and,cliffBase,
    add_le_iff_nonpos_right, mul_nonpos_iff, not_le.mpr (by positivity : (0:ℝ)<(1/2)^a),
    (by positivity : (0:ℝ)≤(1/2)^a), sub_nonpos, false_and, or_false]

theorem cliff_full_iff (v : 2 ≤ a) (p : 1 < x) :
    cliffExponent a (1/log x)=a ↔ x^a ≤ cliffBase a x := by
  have h : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have n := zero_lt_one.trans p
  have b := (cliff_base a n).1
  have z : cliffExponent a (1/log x) ≤ a := min_le_left _ _
  rw [le_antisymm_iff,and_iff_right z,cliffExponent,le_min_iff,le_max_iff,cliff_parameter a p,
    le_div_iff₀ (log_pos p),← log_pow,log_le_log_iff (pow_pos n a) b]
  simp [not_le.mpr h]

end FormalResearch.Discrete.Paths.Fan
