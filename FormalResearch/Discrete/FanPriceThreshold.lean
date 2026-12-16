import FormalResearch.Discrete.FanBothExact

/-!
# The exact transition for saturation of the mixed cover

Write v=(1−p)/p. The switch is at t=v in the scalar comparison:
use the log chord to the left, a supporting tangent to the right.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


def FullMixed (d : ℕ) (P : ℝ) :=
  let v := (1-P)/P
  v < 1 ∧ 1 ≤ (1+v)*(1-v^2)^(d-1)

theorem chord_from_one (hp : 0 < x) (tn : 0 ≤ τ) (tl : τ ≤ 1) :
    τ*log x ≤ log (1+τ*(x-1)) := by
  let y := 1+τ*(x-1)
  have f : 0 < y := by
    rcases tn.eq_or_lt with z|z
    · simp [y,← z]
    · unfold y; linarith only [mul_pos z hp,tl]
  have g := Real.log_le_sub_one_of_pos (div_pos hp f)
  rw [Real.log_div hp.ne' f.ne'] at g
  have h := Real.log_le_sub_one_of_pos (div_pos one_pos f)
  rw [Real.log_div one_ne_zero f.ne',Real.log_one] at h
  have e : τ*(x/y-1)+(1-τ)*(1/y-1) = 0 := by
    field_simp
    unfold y
    ring
  change _ ≤ log y
  linarith only [e,mul_le_mul_of_nonneg_left g tn,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr tl)]

theorem threshold_left (vp : 0 < v) (vl : v < 1)
    (floor : 1 ≤ (1+v)*(1-v^2)^(d-1)) (tn : 0 ≤ τ) (tl : τ ≤ v) :
    1 ≤ (1+τ)*(1-v*τ)^(d-1) := by
  have x := sub_pos.mpr (pow_lt_one₀ vp.le vl (by decide : 2 ≠ 0))
  have y := sub_pos.mpr ((mul_le_of_le_one_left tn vl.le).trans_lt (tl.trans_lt vl))
  have n := div_nonneg tn vp.le
  have a := (div_le_one vp).mpr tl
  have u := chord_from_one (by positivity : 0 < 1+v) n a
  have t := chord_from_one x n a
  rw [show 1+τ/v*(1+v-1) = 1+τ by field_simp; ring] at u
  rw [show 1+τ/v*(1-v^2-1) = 1-v*τ by field_simp; ring] at t
  have j := Real.log_nonneg floor
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at j
  apply (Real.log_le_log_iff one_pos (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_one]
  linarith only [mul_nonneg n j,u,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (d-1) : (0:ℝ) ≤ _)]

theorem threshold_right (hd : 2 ≤ d) (vp : 0 < v) (vl : v < 1)
    (floor : 1 ≤ (1+v)*(1-v^2)^(d-1)) (tl : v ≤ τ) (qn : 0 ≤ 1-v*τ) :
    1-τ ≤ (1-v*τ)^d := by
  let q := 1-v^2
  have x : 0 < q := sub_pos.mpr (pow_lt_one₀ vp.le vl (by decide : 2 ≠ 0))
  have t : 1-v ≤ q^d := by
    have z := mul_le_mul_of_nonneg_left floor (sub_nonneg.mpr vl.le)
    have h : q^d = q * q^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [h]
    unfold q
    linarith only [z]
  have h : d*q^(d-1)*v ≤ 1 := by
    have f := tangent x.le zero_le_one d
    rw [one_pow,show 1-q = v^2 by unfold q; ring] at f
    apply le_of_mul_le_mul_right _ vp
    linarith only [f,t]
  have k := tangent x.le qn d
  rw [show 1-v*τ-q = v*(v-τ) by unfold q; ring] at k
  linarith only [k,t,mul_le_mul_of_nonpos_right h (sub_nonpos.mpr tl)]
end FormalResearch.Discrete.Paths.Fan
