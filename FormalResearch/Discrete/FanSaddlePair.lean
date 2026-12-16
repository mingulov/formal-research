import FormalResearch.Discrete.FanSaddlePrice

/-!
# Any two labels pay the full repeated price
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

theorem saddle_pair (r : SaddleWall R v q M u P Q τ α ε) (w : y ≠ z) :
    u ≤ q.p y + q.p z ∧ 2*P-ε/16 ≤ q.p y + q.p z := by
  refine ⟨slate_pair r.size (saddle_pos r) r.unit
    (fun i => (saddle_under r i).trans_le r.hi) w,?_⟩
  have t (i : V) (_ : i ∈ (univ : Finset V)) :
      q.p i ≤ Q + (q.p y-Q)*(if i=y then 1 else 0) +
        (q.p z-Q)*(if i=z then 1 else 0) := by
    by_cases a : i=y
    · subst i
      rw [if_pos rfl,if_neg w]
      linarith
    rw [if_neg a]
    by_cases b : i=z
    · subst i
      rw [if_pos rfl]
      linarith
    rw [if_neg b]
    linarith only [saddle_under r i]
  have h := sum_le_sum t
  rw [q.total,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at h
  simp only [sum_ite_eq',mem_univ,if_true] at h
  have n : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast r.size
  have p := r.pos.trans_le r.lo
  have q' : 0 ≤ Q := by linarith only [p,r.mid,r.pos]
  linarith only [h,r.bound,mul_le_mul_of_nonneg_right n q']


theorem saddle_more (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) :
    P-ε/16 ≤ q.p z ∧ ε/2 ≤ q.p z ∧ α*τ ≤ q.p z ∧ q.p y ≤ (3/2)*q.p z := by
  have b := (saddle_pair r d).2
  have h := saddle_peak r e
  have w := (saddle_error r).2.2.2.2.2
  constructor
  · linarith only [b,h]
  constructor
  · linarith only [b,h,r.pos,r.lo]
  constructor
  · linarith only [b,h,w,r.pos,r.lo]
  linarith only [b,h,r.pos,r.lo]

theorem saddle_hidden (r : SaddleWall R v q M u P Q τ α ε)
    (e : rimHigh R v q (α*τ) y) (d : z ≠ y) {x : V}
    (g : R (sides x y)) (h : R (sides x z)) : v.p x < α := by
  by_contra! i
  have j := saddle_bad r x ⟨⟨y,e,g⟩,i⟩
  apply j.not_ge
  have t : P ≤ u := by linarith only [r.pos,r.mid,r.hi]
  refine t.trans ((saddle_pair r d).1.trans ?_)
  rw [gauge_pair_mass _ d]
  exact q.mass_le (by rintro i (rfl|rfl);exact h;exact g)

end FormalResearch.Discrete.Paths.Fan
