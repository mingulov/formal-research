import FormalResearch.Discrete.FanSaddleLarge

/-!
# A pointwise penalty for any overpriced label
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

theorem saddle_point (r : SaddleWall R v q M u P Q τ α ε)
    (e : h=v.mass (rimLive R v q (α*τ))) (l : Q ≤ q.p z) (y : V) :
    h*brushCol R v y + h*(h-1/2)*(if y=z then 1 else 0) ≤
      h*(1/2) + (h-1/2)*(gameSlice R (saddleBulk R v q α τ) v y + M*α) +
        M*(α*τ) + @ite ℝ (q.p y < α*τ) (Classical.propDecidable _) 1 0 := by
  have b := saddle_height r e
  have d := (saddle_bulk r e).2
  have g := mul_pos (saddle_pos r) r.gap
  have hp : 0 < h := by linarith only [b,g]
  have j : 0 ≤ h-1/2 := by linarith only [b,g]
  have n := (saddle_error r).2.1
  have m : 0 < (M:ℝ)*(α*τ) := by rw [← mul_assoc];exact mul_pos n r.gap
  have k := mul_nonneg j (add_nonneg
    (game_slice_bound R (saddleBulk R v q α τ) v y).1 n.le)
  by_cases t : y=z
  · rw [if_pos t,mul_one]
    have a := mul_le_mul_of_nonneg_left (saddle_large r e (z:=y) (t.symm ▸ l)) hp.le
    have w := mul_le_mul_of_nonneg_right d m.le
    split_ifs <;> linarith only [a,w,m,k]
  rw [if_neg t,mul_zero,add_zero]
  by_cases u : q.p y < α*τ
  · have a : brushCol R v y ≤ 1 := Law.mass_one _ _
    rw [if_pos u]
    linarith only [k,m,d,mul_le_mul_of_nonneg_left a hp.le,hp]
  rw [if_neg u,add_zero]
  rcases le_or_gt (brushCol R v y) (1/2) with f|f
  · linarith only [mul_le_mul_of_nonneg_left f hp.le,k,m]
  have a : rimHigh R v q (α*τ) y := ⟨le_of_not_gt u,f.le⟩
  have v' : brushCol R v y ≤ h := by
    rw [e]
    exact v.mass_le fun x p => ⟨y,a,p⟩
  linarith only [m,v',mul_le_mul_of_nonneg_left (saddle_cover r a) j]

end FormalResearch.Discrete.Paths.Fan
