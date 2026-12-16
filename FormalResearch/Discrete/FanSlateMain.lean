import FormalResearch.Discrete.FanSlateLight

/-!
# All targets in the sparse-copy range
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

theorem slate_main (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (n : 1 ≤ s) (c : C=s^J.card) (m : 2 ≤ M) (q : C ≤ W.card)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C))
    (size : Fintype.card V ≤ M) (cap : (1/2:ℝ)^U.card ≤ 1/4)
    (u : M*(1/2:ℝ)^U.card = 1+(1/2)^U.card) (k : 4*rimK M ≤ s) :
    Spread A p R (slateConstant U.card M*C) := by
  have l := rim_k m
  have a : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  have t : gaugeBudget (rimK M) C ≤ slateConstant U.card M*C := by
    unfold rimK
    rw [gauge_constant]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans a)
  by_cases b : ∃ y, 1/2 ≤ brushCol R (p 1) y ∧ gaugeCut U.card W.card s ≤ (p 0).p y
  · obtain ⟨y,f,h⟩ := b
    exact spread_enlarge (gauge_high r e n f h)
      (c.symm.le.trans ((gauge_budget l a).2.2.trans t))
  push Not at b
  have h : s ≤ W.card := by
    refine le_trans ?_ q
    rw [c]
    simpa using pow_le_pow_right₀ n (card_pos.mpr r.nonempty)
  obtain ⟨row,col⟩ := brush_means p R
  by_cases i : ∃ v, (1/2)^U.card ≤ (p 0).p v
  · obtain ⟨v,f⟩ := i
    have d : 0 < 1/2-brushCol R (p 1) v := sub_pos.mpr
      (lt_of_not_ge fun x => (b v x).not_ge ((gauge_price n r.size).2.1.trans f))
    have g : 1 ≤ M*(p 0).p v :=
      le_trans (by rw [u];exact le_add_of_nonneg_right (by positivity))
        (mul_le_mul_of_nonneg_left f (by positivity))
    obtain ⟨y,_,_,j,_,debt⟩ := gauge_debt size (col.trans e) g rfl d
    have y' := (b y j.le).le
    refine spread_enlarge (gauge_regular r e n c l w f rfl d y' j debt ?_) t
    have x := (mul_le_mul_of_nonneg_left y'
      (by linarith only [l] : 0 ≤ 4*rimK M)).trans (slate_small m U.card h k)
    unfold rimK at x
    linarith only [debt,mul_le_mul_of_nonneg_right x (sub_pos.mpr j).le,sub_pos.mpr j]
  push Not at i
  let _ : Nonempty V := ⟨(p 0).exists_pos.choose⟩
  obtain ⟨y,j⟩ := game_max (p 0) (col.trans e)
  have o : Slate R (p 1) (p 0) M U.card W.card s y :=
    ⟨size,m,cap,u,k,h,j,col.trans e,row.trans e,i,b⟩
  exact spread_enlarge (slate_light r e o n a w)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans a))

end FormalResearch.Discrete.Paths.Fan
