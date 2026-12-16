import FormalResearch.Discrete.FanCuspSetup

/-!
# The total deficient mass must cross half with linear slack
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

theorem cusp_error (r : CuspBarrier R v q B w u τ δ T) :
    0 < δ ∧ q.mass T ≤ δ ∧ 100*δ ≤ u*τ := by
  have p : 0 < δ := by linarith only [r.err,mul_pos (pow_pos r.pos 2) r.gap]
  refine ⟨p,r.rare.trans (mul_le_of_le_one_right p.le
    (by linarith only [r.small])),?_⟩
  linarith only [r.err,mul_le_mul_of_nonneg_right r.cap (mul_pos r.pos r.gap).le,p]

theorem cusp_excess (r : CuspBarrier R v q B w u τ δ T) :
    u*τ/2 < tollMass v B - 1/2 := by
  obtain ⟨p,e,k⟩ := cusp_error r
  by_contra! m
  have d : q.av (fun y => brushCol R v y + τ*brushMark R w y) ≤
      q.av (fun y => (1/2+u*τ/2+δ) + if T y then 1 else 0) := by
    apply q.av_le
    intro y
    by_cases h : T y
    · have l : brushCol R v y ≤ 1 := Law.mass_one _ _
      rw [brushMark,if_pos h]
      split_ifs <;> linarith only [r.gap,r.small,l,p,k]
    rw [if_neg h,add_zero,brushMark]
    by_cases a : R (sides w y)
    · rw [if_pos a]
      linarith only [r.cold y h a,p,k]
    rw [if_neg a,mul_zero,add_zero]
    rcases le_total (brushCol R v y) (1/2) with b|b
    · linarith only [b,p,k]
    have z : tollSlice R v B y ≤ tollMass v B := (game_slice_bound _ _ _ _).2
    linarith only [r.high y h b,z,m]
  rw [Law.av_add,r.col,Law.av_scale,Law.av_add,Law.av_const] at d
  change 1/2 + τ*brushRow R q w ≤ 1/2+u*τ/2+δ + q.mass T at d
  linarith only [d,e,k,p,mul_le_mul_of_nonneg_left r.bulk r.gap.le]

theorem cusp_slack (r : CuspBarrier R v q B w u τ δ T) :
    2*δ < (tollMass v B - 1/2)*u ∧ 4*δ < tollMass v B - 1/2 := by
  obtain ⟨p,_,k⟩ := cusp_error r
  have h := cusp_excess r
  constructor
  · linarith only [p,r.err,mul_lt_mul_of_pos_right h r.pos]
  linarith only [p,k,h]

end FormalResearch.Discrete.Paths.Fan
