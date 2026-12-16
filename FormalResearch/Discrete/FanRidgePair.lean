import FormalResearch.Discrete.FanRidgeBridge

/-!
# Every low pair has enough weight and a large sum of degrees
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

theorem ridge_pair_size (r : RidgeBarrier R v q M u P Q τ α ε)
    (s : ((M:ℝ)-1)*Q ≤ 1) (w : y ≠ z) : Q ≤ q.p y + q.p z := by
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
    linarith only [ridge_under r i]
  have h := sum_le_sum t
  rw [q.total,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at h
  simp only [sum_ite_eq',mem_univ,if_true] at h
  have n : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast r.size
  linarith only [h,s,mul_le_mul_of_nonneg_right n
    (by linarith only [r.mid,r.lo,r.pos] : 0 ≤ Q)]

theorem ridge_three (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) (f : w ≠ y) (o : z ≠ w) :
    3/2 ≤ brushCol R v y + brushCol R v z + brushCol R v w := by
  obtain ⟨n,b⟩ := ridge_debt r e
  have t := (sum_le_sum_of_subset_of_nonneg (subset_univ ({z,w}:Finset V))
    (fun i _ _ => n i)).trans_eq b
  rw [sum_pair o,ridgeDebt,ridgeDebt,if_neg d,if_neg f] at t
  have j : q.p y ≤ q.p z := by linarith only [ridge_more r e d,ridge_thin r e,r.pos]
  have k : q.p y ≤ q.p w := by linarith only [ridge_more r e f,ridge_thin r e,r.pos]
  have p := (mul_pos r.cost r.gap).trans_le (ridge_height_at r e).1.1
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right j (sub_nonneg.mpr (ridge_only r e d).le),
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (ridge_only r e f).le)]

end FormalResearch.Discrete.Paths.Fan
