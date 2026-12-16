import FormalResearch.Discrete.FanRidgePrice

/-!
# A unique high column lighter than all other labels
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

theorem ridge_under (r : RidgeBarrier R v q M u P Q τ α ε) (z : V) : q.p z < Q := by
  let h := v.mass (rimLive R v q (α*τ))
  have b := ridge_pressure r (h:=h) rfl
  have e := (ridge_height r (h:=h) rfl).1
  have x : 0 < h-1/2 := by linarith only [e,mul_pos (ridge_pos r) r.gap]
  have n := mul_pos x r.pos
  by_contra! k
  have a : P+ε ≤ q.mass (rimLarge q Q) := by
    refine r.mid.trans (k.trans ?_)
    rw [← Law.mass_single]
    exact q.mass_le fun y d => (show y=z from d).symm ▸ k
  have j := mul_le_mul_of_nonneg_left a (mul_nonneg
    (by linarith only [x] : 0 ≤ h) x.le)
  have t : 128*(M*α) ≤ ε := by
    linarith only [r.err,mul_le_mul_of_nonneg_left r.cap r.pos.le,r.pos]
  have c := mul_le_mul_of_nonneg_right e r.pos.le
  have d := mul_le_mul_of_nonneg_right (by linarith only [x] : 1/2 ≤ h) n.le
  linarith only [b,j,mul_le_mul_of_nonneg_left t x.le,c,d,n,congrArg (fun t => t*τ) r.err]

theorem ridge_thin (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) : q.p y < P := by
  by_contra! h
  have i : rimHigh R v q (α*τ) y :=
    ⟨by linarith only [(ridge_error r).2.2.2.2.2,h,r.pos,r.lo],e⟩
  have b : brushCol R v y ≤ v.mass (fun x => v.p x < α) := by
    apply v.mass_le
    intro x f
    by_contra! p
    have j := ridge_bad r x ⟨y,i,f⟩ p
    apply j.not_ge
    apply le_trans h
    rw [← Law.mass_single]
    exact q.mass_le fun z a => (show z=y from a).symm ▸ f
  linarith only [b,e,cusp_rare r.size v r.cost.le,(ridge_error r).2.2.2.1,r.cap]

theorem ridge_more (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (w : z ≠ y) : P+ε ≤ q.p z := by
  have t (i : V) (_ : i ∈ (univ : Finset V)) :
      q.p i ≤ Q + (q.p y-Q)*(if i=y then 1 else 0) +
        (q.p z-Q)*(if i=z then 1 else 0) := by
    by_cases a : i=y
    · subst i
      rw [if_pos rfl,if_neg w.symm]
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
  linarith only [h,r.bound,ridge_thin r e,mul_le_mul_of_nonneg_right n
    (by linarith only [r.mid,r.lo,r.pos] : 0 ≤ Q)]

end FormalResearch.Discrete.Paths.Fan
