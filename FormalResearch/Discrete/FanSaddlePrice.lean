import FormalResearch.Discrete.FanSaddlePoint

/-!
# All column priors are below the crossing price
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

theorem saddle_pressure (r : SaddleWall R v q M u P Q τ α ε)
    (e : h=v.mass (rimLive R v q (α*τ))) (l : Q ≤ q.p z) :
    h*(h-1/2)*q.p z ≤ (h-1/2)*(P*h+M*α) + 2*M*(α*τ) := by
  have t := q.av_le (saddle_point r e l)
  rw [Law.av_add,Law.av_scale,r.col,Law.av_scale,Law.av_add,Law.av_add,Law.av_add,
    Law.av_const,Law.av_scale,Law.av_add,Law.av_const,Law.av_const] at t
  have x := cusp_rare r.size q (mul_pos r.cost r.gap).le
  have j : 0 ≤ h-1/2 := by linarith only [saddle_height r e,mul_pos (saddle_pos r) r.gap]
  rw [← Law.mass_single q z]
  rw [Law.mass] at x ⊢
  linarith only [t,x,mul_le_mul_of_nonneg_left (saddle_bulk r e).1 j]

theorem saddle_under (r : SaddleWall R v q M u P Q τ α ε) (z : V) :
    q.p z < Q := by
  by_contra! l
  let h := v.mass (rimLive R v q (α*τ))
  have b := saddle_pressure r (h:=h) rfl l
  have e := saddle_height r (h:=h) rfl
  have x : 0 < h-1/2 := by linarith only [e,mul_pos (saddle_pos r) r.gap]
  have n := mul_pos x r.pos
  have j := mul_le_mul_of_nonneg_left (r.mid.trans l) (mul_nonneg
    (by linarith only [x] : 0 ≤ h) x.le)
  have c := mul_le_mul_of_nonneg_right e r.pos.le
  have d := mul_le_mul_of_nonneg_right (by linarith only [x] : 1/2 ≤ h) n.le
  linarith only [b,j,mul_le_mul_of_nonneg_left (saddle_error r).2.2.2.2.1 x.le,
    c,d,n,congrArg (fun t => t*τ) r.err]

end FormalResearch.Discrete.Paths.Fan
