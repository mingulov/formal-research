import FormalResearch.Discrete.FanPhaseIntegrate

/-!
# The exact algebraic scale for a width and a target cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {ε : ℝ}

def phasePrice (d a b m : ℕ) (P : ℝ) := ((b:ℝ)*P^a)^d*(m:ℝ)^(d-1)

def phaseLoad (d : ℕ) (C P ε : ℝ) :=
  4*C*(4*C*(1+d))^d/(P*ε*ε^d)

theorem phase_cancel (hd : 1 ≤ d) (hp : 0 < P)
    (a : ℕ) (β : ℝ) :
    (2*C/P^(a*d)) * (2*((m:ℝ)*(β*((1+d:ℝ)/m))^d)) =
      4*C*(β*(1+d))^d/(P^(a*d)*(m:ℝ)^(d-1)) := by
  have n : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← mul_div_assoc β,div_pow,
    show (m:ℝ)^d = m*(m:ℝ)^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd]]
  field_simp
  ring

theorem phase_unlock (hd : 1 ≤ d) (hp : 0 < P) (ne : 0 < ε)
    (e : (b:ℝ)*(β*ε) = 4*C)
    (z : P*ε ≤ (2*C/P^(a*d)) * (2*((m:ℝ)*(β*((1+d:ℝ)/m))^d))) :
    phasePrice d a b m P ≤ phaseLoad d C P ε := by
  have n : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [phase_cancel hd hp,le_div_iff₀ (by positivity)] at z
  rw [phaseLoad,le_div_iff₀ (by positivity)]
  calc
    _ = P*ε*(P^(a*d)*(m:ℝ)^(d-1))*((b:ℝ)*ε)^d := by
      rw [phasePrice,mul_pow,← pow_mul,mul_pow]; ring
    _ ≤ 4*C*(β*(1+d))^d*((b:ℝ)*ε)^d :=
      mul_le_mul_of_nonneg_right z (by positivity)
    _ = _ := by
      rw [mul_assoc (4*C),← mul_pow,show β*(1+d)*((b:ℝ)*ε) = 4*C*(1+d) by
        rw [← e]; ring]

omit [NeZero m] in
theorem phase_short {t : ℝ} (hd : 1 ≤ d) (hp : 0 < P) (pl : P ≤ 1)
    (ht : 1 < t) (tp : t*P ≤ 1) (y : (m:ℝ) ≤ t^a) (b : ℕ) :
    phasePrice d a b m P ≤ (b:ℝ)^d := by
  have e : P^d*t^(d-1) ≤ 1 := by
    rw [show P^d = P*P^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd],
      mul_assoc,← mul_pow,mul_comm P t]
    exact mul_le_one₀ pl (by positivity) (pow_le_one₀ (by positivity) tp)
  rw [phasePrice,mul_pow,mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) y _)
    (by positivity : 0 ≤ (P^a)^d)) ?_
  have l := pow_le_one₀ (by positivity : 0 ≤ P^d*t^(d-1)) e (n:=a)
  simpa only [mul_pow,← pow_mul,mul_comm] using l

end FormalResearch.Discrete.Paths.Fan
