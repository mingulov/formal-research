import FormalResearch.Discrete.FanDriftOnset

/-!
# Reading the maximum in the original width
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

theorem drift_onset_log (a : ℕ) (h : Drift b d 2 ν C) (c : 1 ≤ C) :
    0 < driftOnset a b ν ∧ 0 < hingeOnset a b d ∧
      |log (hingeOnset a b d)-log (driftOnset a b ν)| ≤ 2*C := by
  let u : ℝ := (1/2)^a
  let t := log (log (b:ℝ))
  let z := log (b:ℝ)
  have zp := zero_lt_one.trans_le h.pos
  have tp := zero_lt_one.trans_le h.large
  have up : 0 < u := by unfold u;positivity
  have uq : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have bp : (0:ℝ)<b := by exact_mod_cast h.width
  obtain ⟨l,p,_,_,_,_,_,_⟩ := mesa_data a h.width h.count
  have lp := zero_lt_one.trans_le l
  have r : 0 < mesaB b d * exp (u*hingeGap b d 2) := by positivity
  refine ⟨by unfold driftOnset;positivity,lp.trans_le (le_max_left _ _),?_⟩
  have j : |log (mesaB b d * exp (u*hingeGap b d 2))-(z-2*t+u*(ν+2)*t)| ≤ 2*C := by
    rw [log_mul p.ne' (exp_pos _).ne',log_exp]
    obtain ⟨k,m⟩ := abs_le.mp h.scale
    obtain ⟨f,g⟩ := abs_le.mp h.gap
    have b0 := mul_le_mul_of_nonneg_right uq (zero_le_one.trans c)
    unfold z t
    apply abs_le.mpr
    constructor <;> linarith only [k,m,b0,mul_le_mul_of_nonneg_left f up.le,
      mul_le_mul_of_nonneg_left g up.le]
  have f := drift_max (h.index.trans (by linarith only [c] : C ≤ 2*C)) j tp.le
  have x := cliff_log_max lp r zero_lt_one
  simp only [div_one] at x
  rw [x] at f
  unfold driftOnset
  rw [log_mul (by positivity) (by positivity),log_div bp.ne' zp.ne',log_rpow zp]
  exact f

end FormalResearch.Discrete.Paths.Fan
