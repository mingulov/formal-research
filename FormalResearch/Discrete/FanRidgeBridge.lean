import FormalResearch.Discrete.FanRidgeBalance

/-!
# Every low label needs a light but significant bridge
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

theorem ridge_bridge (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) :
    ∃ x, R (sides x y) ∧ R (sides x z) ∧ α*τ ≤ v.p x := by
  obtain ⟨n,b⟩ := ridge_debt r e
  have j := (single_le_sum (s:=univ) (fun i _ => n i) (mem_univ z)).trans_eq b
  rw [ridgeDebt,if_neg d] at j
  have h := (ridge_height_at r e).2.1
  have z' : q.p z ≤ 1 := by rw [← Law.mass_single];exact q.mass_one _
  have i : q.p y+ε ≤ q.p z := by linarith only [ridge_thin r e,ridge_more r e d]
  have g : (M:ℝ)*(α*τ) < brushCol R v y + brushCol R v z - 1 := by
    by_contra! k
    have p := mul_le_mul_of_nonneg_left k (q.nn z)
    have f := mul_le_mul_of_nonneg_right i (sub_nonneg.mpr e)
    have t := mul_le_mul_of_nonneg_right h r.pos.le
    have m := mul_le_mul_of_nonneg_right z' (by
      rw [← mul_assoc];exact (mul_pos (ridge_error r).2.1 r.gap).le :
        0 ≤ (M:ℝ)*(α*τ))
    linarith only [j,p,f,t,m,congrArg (fun t => t*τ) r.err,
      mul_pos (mul_pos r.pos (ridge_pos r)) r.gap]
  have a := spread_overlap v (fun x => R (sides x y)) (fun x => R (sides x z))
  have hp : 0 < (M:ℝ)*(α*τ) := by
    rw [← mul_assoc];exact mul_pos (ridge_error r).2.1 r.gap
  obtain ⟨x,⟨u,w⟩,l⟩ := spread_max r.size (hp.trans_le (g.le.trans a))
  exact ⟨x,u,w,le_of_mul_le_mul_left (g.le.trans (a.trans l))
    (zero_lt_one.trans_le (ridge_error r).1)⟩

theorem ridge_tiny (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) {x : V}
    (h : R (sides x y)) (l : R (sides x z)) : v.p x < α := by
  by_contra! f
  have j := ridge_bad r x ⟨y,(ridge_height_at r e).1,h⟩ f
  apply j.not_ge
  apply le_trans (show P ≤ q.p z by linarith only [ridge_more r e d,r.pos])
  rw [← Law.mass_single]
  exact q.mass_le fun i b => (show i=z from b).symm ▸ l

end FormalResearch.Discrete.Paths.Fan
