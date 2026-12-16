import FormalResearch.Discrete.FanFiniteAdjust

/-!
# A uniform weighted obstruction, including the subthreshold matrices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {ε : ℝ}

theorem finite_weight (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (n : 0 ≤ β) (b : β ≤ 1/2) (z : 2*β ≤ δ*P)
    (u : FiniteAt A (3*m) P C) (t : 4*C ≤ (W.card:ℝ)*(β*ε))
    (f : FiniteTable m) :
    h*finiteMean m f - P*(1+ε) ≤
      (2*C*h^U.card/P^(U.card*J.card+U.card)) *
        finiteChance f (overlapLater β n (by linarith)) U J := by
  have l : h*finiteMean m f ≤ 1 :=
    (mul_le_mul_of_nonneg_left (finite_mean_range f).2 hn).trans (by simpa)
  by_cases d : P*(1+ε) ≤ h*finiteMean m f
  · obtain ⟨L,ll,lv,lo,lm,lg,lp⟩ := finite_adjust hp pl hh o e d l n b z
    have g := finite_test r ne hj hi hw hp u f lv hh lo n (by linarith) lm
    have v := finite_low_price hp ll lp n e t
    have a := mul_le_mul_of_nonneg_left lg c
    simp only [div_eq_mul_inv] at g v a ⊢
    linarith only [g,v,a,k,l,show 0 < P*(1+ε) by positivity]
  refine le_trans (sub_nonpos.mpr (le_of_not_ge d)) (mul_nonneg (by positivity) ?_)
  apply av_nn
  intro y
  unfold finiteGrid
  split
  · exact Law.mass_nonneg ..
  exact le_rfl

end FormalResearch.Discrete.Paths.Fan
