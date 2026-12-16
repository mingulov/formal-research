import FormalResearch.Discrete.FanDriftTail

/-!
# The upper transition in terms of the original integer width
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

def driftPeak (a b : ℕ) (y ν : ℝ) :=
  ((b:ℝ)/(log b)^2)^a * driftTail a (hingeGamma a y) (ν+2) (log b)

theorem drift_peak_log (v : 2 ≤ a) (p : 0 < y) (h : Drift b d y ν C) :
    0 < driftPeak a b y ν ∧ 0 < hingePeak a b d y ∧
    |log (hingePeak a b d y)-log (driftPeak a b y ν)| ≤
      a*(2*C+driftPenalty (ν+2)) := by
  obtain ⟨t,k⟩ := drift_tail a (hingeGamma a y) (ν+2) (zero_lt_one.trans_le h.pos) h.large
  have u := (hinge_shape v p h.count h.window rfl).1
  have r := (mesa_data a h.width h.count).2.1
  have l := drift_lipschitz v p rfl h.gap
  have bp : (0:ℝ)<b := by exact_mod_cast h.width
  have xp := zero_lt_one.trans_le h.pos
  refine ⟨by unfold driftPeak;positivity,by unfold hingePeak;positivity,?_⟩
  rw [driftPeak,hingePeak,log_mul (by positivity) u.ne',log_pow,
    log_mul (by positivity) t.ne',log_pow,log_div bp.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  obtain ⟨i,j⟩ := abs_le.mp h.scale
  obtain ⟨f,g⟩ := abs_le.mp k
  obtain ⟨m,n⟩ := abs_le.mp l
  apply abs_le.mpr
  constructor <;> linarith only [f,g,m,n,mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) a)]

end FormalResearch.Discrete.Paths.Fan
