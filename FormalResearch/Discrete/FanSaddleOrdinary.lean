import FormalResearch.Discrete.FanSaddleResidual

/-!
# A second cold column forces a strict residual price gap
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

/-- There is always a nonresidual cold column, for any proposed
choice of residual. The bulk row witnessing this does not use y. -/
theorem saddle_colder (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (z : V) :
    ∃ w, w ≠ y ∧ w ≠ z ∧ τ ≤ 1/2-brushCol R v w := by
  obtain ⟨x,d,f,_⟩ := saddle_macro r
  have g : ∃ w, w ≠ z ∧ R (sides x w) := by
    by_contra! n
    apply ((saddle_under r z).trans_le r.hi).not_ge
    refine d.trans ?_
    rw [← Law.mass_single]
    apply q.mass_le
    intro i j
    exact Classical.byContradiction fun o => n i o j
  obtain ⟨w,n,k⟩ := g
  have j : w ≠ y := by
    rintro rfl
    linarith only [saddle_cold r d f (saddle_high r e).1.1 k,e,r.gap]
  exact ⟨w,j,n,by linarith only [saddle_cold r d f (saddle_more r e j).2.2.1 k]⟩

theorem saddle_rest (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y)
    (b : saddleMissing R v y z α τ) (f : w ≠ y) (o : w ≠ z) :
    q.p w*(1/2-brushCol R v w) ≤
      (q.p y-q.p z)*(brushCol R v y-1/2) + M*(α*τ) := by
  have i := saddle_dual r e f d o
  have j : q.p z ≤ 1 := by rw [← Law.mass_single];exact q.mass_one _
  have k := mul_le_mul_of_nonneg_right j (by exact mul_nonneg (Nat.cast_nonneg M) (mul_pos r.cost r.gap).le :
    0 ≤ (M:ℝ)*(α*τ))
  linarith only [i,k,mul_le_mul_of_nonneg_left (saddle_residual r b) (q.nn z)]

theorem saddle_gain (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y)
    (b : saddleMissing R v y z α τ) :
    ε*τ/2 ≤ (q.p y-q.p z)*(brushCol R v y-1/2) := by
  obtain ⟨w,f,o,k⟩ := saddle_colder r e z
  have j := (saddle_more r e f).1
  have h := mul_le_mul_of_nonneg_right (saddle_error r).2.2.2.2.1 r.gap.le
  linarith only [saddle_rest r e d b f o,h,mul_le_mul_of_nonneg_left k (q.nn w),
    mul_le_mul_of_nonneg_right j r.gap.le,mul_le_mul_of_nonneg_right r.lo r.gap.le,
    mul_pos r.pos r.gap]

end FormalResearch.Discrete.Paths.Fan
