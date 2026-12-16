import FormalResearch.Discrete.FanRidgeSlice

/-!
# A deficit witnessed by a macro row with full repetition mass
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem ridge_height (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : h = v.mass (rimLive R v q (α*τ))) :
    u*τ/2 ≤ h-1/2 ∧ h ≤ 3/4 := by
  refine ⟨?_,e.le.trans (ridge_light r (ridge_bad r))⟩
  obtain ⟨m,n,_,f,_,_⟩ := ridge_error r
  obtain ⟨w,d,a⟩ := cusp_macro r.size (zero_lt_one.trans_le m) r.row (ridge_pos r) r.cap
  have j : α ≤ v.p w := by
    apply le_trans _ a
    rw [le_div_iff₀ (by positivity)]
    linarith only [f,r.cap]
  by_contra! z
  have g : q.av (fun y => brushCol R v y + τ*brushMark R w y) ≤
      q.av (fun y => (1/2+u*τ/2) + @ite ℝ (q.p y < α*τ) (Classical.propDecidable _) 1 0) := by
    apply q.av_le
    intro y
    by_cases t : q.p y < α*τ
    · have l : brushCol R v y ≤ 1 := Law.mass_one _ _
      rw [brushMark,if_pos t]
      split_ifs <;> linarith only [r.gap,r.small,l,mul_pos (ridge_pos r) r.gap]
    rw [if_neg t,add_zero,brushMark]
    by_cases b : R (sides w y)
    · rw [if_pos b]
      linarith only [ridge_cold r d j (le_of_not_gt t) b,mul_pos (ridge_pos r) r.gap]
    rw [if_neg b,mul_zero,add_zero]
    rcases le_or_gt (brushCol R v y) (1/2) with l|l
    · linarith only [l,mul_pos (ridge_pos r) r.gap]
    have i : brushCol R v y ≤ h := by
      rw [e]
      exact v.mass_le (fun x u => ⟨y,⟨le_of_not_gt t,l.le⟩,u⟩)
    linarith only [i,z]
  rw [Law.av_add,r.col,Law.av_scale,Law.av_add,Law.av_const] at g
  have k := cusp_rare r.size q (mul_pos r.cost r.gap).le
  rw [Law.mass] at k
  change u ≤ q.av (brushMark R w) at d
  linarith only [g,k,mul_le_mul_of_nonneg_right f r.gap.le,
    mul_le_mul_of_nonneg_left d r.gap.le,mul_pos (ridge_pos r) r.gap]

end FormalResearch.Discrete.Paths.Fan
