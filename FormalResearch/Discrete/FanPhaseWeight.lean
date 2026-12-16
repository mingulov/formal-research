import FormalResearch.Discrete.FanPhaseCover

/-!
# One weighted inequality for diagonal and mixed tables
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

theorem phase_charge_nn (f : FiniteTable m) (q : Law (Fin 3)) (S J : Finset I)
    (n : 0 ≤ h) (l : 0 ≤ P) (B : ℕ → Prop) : 0 ≤ phaseCharge f q S J h P B := by
  refine mul_nonneg (pow_nonneg (div_nonneg n l) _) (av_nn _ ?_)
  intro y
  unfold phaseGrid finiteGrid
  split_ifs
  · exact Law.mass_nonneg ..
  all_goals exact le_rfl

theorem phase_cost_nn (f : FiniteTable m) (q : Law (Fin 3)) (S J : Finset I)
    (n : 0 ≤ h) (l : 0 ≤ P) : 0 ≤ phaseCost f q S J h P :=
  add_nonneg (phase_charge_nn f q ∅ J n l _) (phase_charge_nn f q S J n l _)

theorem phase_test (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P)
    (u : FiniteAt A (3*m) P C) (f : FiniteTable m)
    (l : L ≤ 1) (v : h ≤ 1) (o : 1 ≤ L+h) (n : 0 ≤ β) (b : β ≤ 1)
    (e : (1-β)*L+β*(h*finiteMean m f) = P) :
    1 ≤ C * ((L/P)^W.card + (L+h-1)/P +
      phaseCost f (overlapLater β n b) S J h P / P^(U.card*J.card)) := by
  let q := overlapEarlier L h l v o
  let w := overlapLater β n b
  have a : q.mass (fun r => r ≠ 2) = L := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  have t : q.mass (fun r => r ≠ 1) = h := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (2:Fin 3) ≠ 1 by decide]
  have y : Paths.density (sides (finiteSplit m q) (finiteSplit m w)) (finiteRel f) = P := by
    rw [finite_degree,a,t]
    exact e
  have N : Fintype.card (FiniteLetter m) ≤ 3*m := by simp [FiniteLetter]
  have k := phase_cover r ne s hj hi hw hp y (u N _ _ y)
  rw [a,t] at k
  exact k

theorem phase_weight (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (n : 0 ≤ β) (b : β ≤ 1/2) (z : 2*β ≤ δ*P)
    (u : FiniteAt A (3*m) P C) (t : 4*C ≤ (W.card:ℝ)*(β*ε))
    (f : FiniteTable m) :
    h*finiteMean m f - P*(1+ε) ≤
      (2*C/P^(U.card*J.card)) * phaseCost f (overlapLater β n (by linarith)) S J h P := by
  have l : h*finiteMean m f ≤ 1 :=
    (mul_le_mul_of_nonneg_left (finite_mean_range f).2 hn).trans (by simpa)
  by_cases d : P*(1+ε) ≤ h*finiteMean m f
  · obtain ⟨L,ll,lv,lo,lm,lg,lp⟩ := finite_adjust hp pl hh o e d l n b z
    have g := phase_test r ne s hj hi hw hp u f lv hh lo n (by linarith) lm
    have v := finite_low_price hp ll lp n e t
    have a := mul_le_mul_of_nonneg_left lg c
    simp only [div_eq_mul_inv] at g v a ⊢
    linarith only [g,v,a,k,l,show 0 < P*(1+ε) by positivity]
  refine le_trans (sub_nonpos.mpr (le_of_not_ge d)) (mul_nonneg (by positivity) ?_)
  exact phase_cost_nn f _ S J hn hp.le

end FormalResearch.Discrete.Paths.Fan
