import FormalResearch.Discrete.FanRimScale

/-!
# The surplus method away from logarithmic copy counts
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem rim_sparse (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (n : 1 ≤ s) (c : C=s^J.card) (m : 2 ≤ M) (q : C ≤ W.card)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C))
    (size : Fintype.card V ≤ M) (u : M*(1/2:ℝ)^U.card = 1)
    (k : 4*rimK M ≤ s) :
    Spread A p R (gaugeBudget (rimK M) C) := by
  have l := rim_k m
  have a : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  by_cases b : ∃ y, 1/2 ≤ brushCol R (p 1) y ∧ gaugeCut U.card W.card s ≤ (p 0).p y
  · obtain ⟨y,f,h⟩ := b
    exact spread_enlarge (gauge_high r e n f h) (c.symm.le.trans (gauge_budget l a).2.2)
  push Not at b
  obtain ⟨v,g⟩ := gauge_max (p 0) size
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have i : (1/2)^U.card ≤ (p 0).p v := le_of_mul_le_mul_left (u.le.trans g) mp
  have d : 0 < 1/2-brushCol R (p 1) v := sub_pos.mpr
    (lt_of_not_ge fun h => (b v h).not_ge ((gauge_price n r.size).2.1.trans i))
  obtain ⟨y,_,_,f,_,debt⟩ := gauge_debt size ((brush_means p R).2.trans e) g rfl d
  have j := (b y f.le).le
  refine gauge_regular r e n c l w i rfl d j f debt ?_
  have p' := zero_lt_one.trans_le n
  have h : s ≤ C := by
    rw [c]
    simpa using pow_le_pow_right₀ n (card_pos.mpr r.nonempty)
  have t : gaugeCut U.card W.card s ≤ 1/s := by
    apply max_le
    · exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) p'.le
    rw [le_div_iff₀ p',mul_comm]
    exact (mul_le_mul_of_nonneg_right (h.trans q) (by positivity)).trans (gauge_half W.card)
  have x : 4*rimK M*(p 0).p y ≤ 1 := by
    have z := (le_div_iff₀ p').mp (j.trans t)
    exact (mul_le_mul_of_nonneg_right k ((p 0).nn y)).trans (by rwa [mul_comm])
  unfold rimK at x
  linarith only [debt,mul_le_mul_of_nonneg_right x (sub_pos.mpr f).le,sub_pos.mpr f]

end FormalResearch.Discrete.Paths.Fan
