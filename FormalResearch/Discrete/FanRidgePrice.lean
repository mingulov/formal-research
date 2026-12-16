import FormalResearch.Discrete.FanRidgeLarge

/-!
# Separating the two prices in the mean inequality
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

theorem ridge_price (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : h = v.mass (rimLive R v q (α*τ))) (y : V) :
    h*brushCol R v y + h*(h-1/2)*(@ite ℝ (rimLarge q Q y) (Classical.propDecidable _) 1 0) ≤
      h*(1/2) + (h-1/2)*gameSlice R (rimLive R v q (α*τ)) v y +
        M*(α*τ) + @ite ℝ (q.p y < α*τ) (Classical.propDecidable _) 1 0 := by
  obtain ⟨j,l⟩ := ridge_height r e
  have hp : 0 < h := by linarith only [j,mul_pos (ridge_pos r) r.gap]
  have np : 0 ≤ h-1/2 := by linarith only [j,mul_pos (ridge_pos r) r.gap]
  have mp : 0 < (M:ℝ)*(α*τ) := by rw [← mul_assoc];exact mul_pos (ridge_error r).2.1 r.gap
  have k := mul_nonneg np (game_slice_bound R (rimLive R v q (α*τ)) v y).1
  by_cases t : rimLarge q Q y
  · rw [if_pos t,mul_one]
    have a := mul_le_mul_of_nonneg_left (ridge_large r e t) hp.le
    have b := mul_le_mul_of_nonneg_right l mp.le
    split_ifs <;> linarith only [a,b,k,mp]
  rw [if_neg t,mul_zero,add_zero]
  by_cases n : q.p y < α*τ
  · have a : brushCol R v y ≤ 1 := Law.mass_one _ _
    rw [if_pos n]
    linarith only [k,mp,l,mul_le_mul_of_nonneg_left a hp.le,hp]
  rw [if_neg n,add_zero]
  rcases le_or_gt (brushCol R v y) (1/2) with g|g
  · linarith only [mul_le_mul_of_nonneg_left g hp.le,k,mp]
  have b : brushCol R v y ≤ gameSlice R (rimLive R v q (α*τ)) v y := by
    exact v.mass_le fun x p => ⟨⟨y,⟨le_of_not_gt n,g.le⟩,p⟩,p⟩
  have a : brushCol R v y ≤ h := by
    rw [e]
    exact b.trans (game_slice_bound _ _ _ _).2
  linarith only [mp,a,mul_le_mul_of_nonneg_left b np]

theorem ridge_pressure (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : h = v.mass (rimLive R v q (α*τ))) :
    h*(h-1/2)*q.mass (rimLarge q Q) ≤
      (h-1/2)*(P*h+M*α) + 2*M*(α*τ) := by
  have g := q.av_le (ridge_price r e)
  rw [Law.av_add,Law.av_scale,r.col,Law.av_scale,Law.av_add,Law.av_add,Law.av_add,
    Law.av_const,Law.av_scale,Law.av_const] at g
  have s := ridge_slice r (ridge_bad r)
  rw [← e] at s
  have k := cusp_rare r.size q (mul_pos r.cost r.gap).le
  have j : 0 ≤ h-1/2 := by linarith only [(ridge_height r e).1,mul_pos (ridge_pos r) r.gap]
  rw [Law.mass] at k ⊢
  linarith only [g,k,mul_le_mul_of_nonneg_left s j]

end FormalResearch.Discrete.Paths.Fan
