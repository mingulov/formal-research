import FormalResearch.Discrete.FanSaddleBulk

/-!
# Putting the peak and the cold deficit on the same scale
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
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_height (r : SaddleWall R v q M u P Q τ α ε)
    (e : h=v.mass (rimLive R v q (α*τ))) :
    u*τ/2 ≤ h-1/2 := by
  have f := (saddle_error r).2.2.2.1
  obtain ⟨w,d,j,_⟩ := saddle_macro r
  by_contra! z
  have g : q.av (fun y => brushCol R v y + τ*brushMark R w y) ≤
      q.av (fun y => (1/2+u*τ/2) + @ite ℝ (q.p y < α*τ) (Classical.propDecidable _) 1 0) := by
    apply q.av_le
    intro y
    by_cases t : q.p y < α*τ
    · have l : brushCol R v y ≤ 1 := Law.mass_one _ _
      rw [brushMark,if_pos t]
      split_ifs <;> linarith only [r.gap,r.small,l,mul_pos (saddle_pos r) r.gap]
    rw [if_neg t,add_zero,brushMark]
    by_cases b : R (sides w y)
    · rw [if_pos b]
      linarith only [saddle_cold r d j (le_of_not_gt t) b,mul_pos (saddle_pos r) r.gap]
    rw [if_neg b,mul_zero,add_zero]
    rcases le_or_gt (brushCol R v y) (1/2) with l|l
    · linarith only [l,mul_pos (saddle_pos r) r.gap]
    have i : brushCol R v y ≤ h := by
      rw [e]
      exact v.mass_le (fun x u => ⟨y,⟨le_of_not_gt t,l.le⟩,u⟩)
    linarith only [i,z]
  rw [Law.av_add,r.col,Law.av_scale,Law.av_add,Law.av_const] at g
  have k := cusp_rare r.size q (mul_pos r.cost r.gap).le
  rw [Law.mass] at k
  change u ≤ q.av (brushMark R w) at d
  linarith only [g,k,mul_le_mul_of_nonneg_right f r.gap.le,
    mul_le_mul_of_nonneg_left d r.gap.le,mul_pos (saddle_pos r) r.gap]


theorem saddle_peak (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) : q.p y < P := by
  by_contra! h
  have i : rimHigh R v q (α*τ) y :=
    ⟨by linarith only [(saddle_error r).2.2.2.2.2,h,r.pos,r.lo],e⟩
  have b : brushCol R v y ≤ v.mass (fun x => v.p x < α) := by
    apply v.mass_le
    intro x f
    by_contra! p
    have j := saddle_bad r x ⟨⟨y,i,f⟩,p⟩
    apply j.not_ge
    apply le_trans h
    rw [← Law.mass_single]
    exact q.mass_le fun z a => (show z=y from a).symm ▸ f
  linarith only [b,e,cusp_rare r.size v r.cost.le,(saddle_error r).2.2.2.1,r.cap]

end FormalResearch.Discrete.Paths.Fan
