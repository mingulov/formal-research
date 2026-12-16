import FormalResearch.Discrete.FanGaugeRegular

/-!
# A half-density upper bound uniform in widths and copy count
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

theorem gauge_joint (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (n : 1 ≤ s) (c : C=s^J.card) (k : 1 ≤ K)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C))
    (size : Fintype.card V ≤ M) (m : 2 ≤ M)
    (g : (M:ℝ)*(M-1:ℕ) ≤ K)
    (z : K*(1/2)^U.card ≤ 3/4) :
    Spread A p R (gaugeBudget K C) := by
  have j := zero_lt_one.trans_le k
  have a : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  by_cases b : ∃ y, 1/2 ≤ brushCol R (p 1) y ∧ gaugeCut U.card W.card s ≤ (p 0).p y
  · obtain ⟨y,f,h⟩ := b
    exact spread_enlarge (gauge_high r e n f h) (c.symm.le.trans (gauge_budget k a).2.2)
  push Not at b
  obtain ⟨v,l⟩ := gauge_max (p 0) size
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have u : (1/2)^U.card ≤ (p 0).p v := by
    have t : (M:ℝ) ≤ K :=
      (le_mul_of_one_le_right mp.le (show (1:ℝ) ≤ (M-1:ℕ) by exact_mod_cast (show 1 ≤ M-1 by omega))).trans g
    apply le_of_mul_le_mul_left _ mp
    linarith only [z,l,mul_le_mul_of_nonneg_right t
      (show 0 ≤ (1/2:ℝ)^U.card by positivity)]
  have d : 0 < 1/2-brushCol R (p 1) v := sub_pos.mpr
    (lt_of_not_ge fun h => (b v h).not_ge ((gauge_price n r.size).2.1.trans u))
  obtain ⟨y,_,ny,f,_,debt⟩ := gauge_debt size ((brush_means p R).2.trans e) l rfl d
  have p' := sub_pos.mpr f
  have t := debt.trans (mul_le_mul_of_nonneg_right g (mul_nonneg ny.le p'.le))
  have q := (b y f.le).le
  refine gauge_regular r e n c k w u rfl d q f t ?_
  have z' := (mul_le_mul_of_nonneg_left
    (q.trans (gauge_price n r.size).2.1) j.le).trans z
  linarith only [t,mul_le_mul_of_nonneg_right z' p'.le]

end FormalResearch.Discrete.Paths.Fan
