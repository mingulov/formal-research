import FormalResearch.Discrete.FanDichotomyJoint

/-!
# Three letters force a strict rate loss in a window above one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_pressure (hp : 0 < P) (pl : P ≤ 1) (c : 1 ≤ C)
    (n : 0 < δ) (l : δ ≤ 1/16) (z : C*δ ≤ 1/8)
    (w : 2*P-1 ≤ δ*P/2)
    (v : FiniteAt A 3 P C) (m : 1 ≤ (parents A i ∩ parents A j).card) :
    ((parents A j).card:ℝ)*P^(parents A i).card ≤ 4*C/(δ*P/2*(δ/2)) := by
  let H := 1-P+δ*P
  let β := δ*P/2 * P^(parents A i).card
  have hh : H ≤ 1 := by unfold H; nlinarith only [hp,l]
  have h : P*(1+δ/2) ≤ H := by unfold H; linarith only [w]
  have eps : 0 < δ/2 := by positivity
  have o : P+H-1 = δ*P := by unfold H; ring
  have s : β ≤ δ*P/2 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hp.le (by linarith))
  have t : δ*P/2 ≤ δ := by nlinarith only [n,pl]
  have k : β ≤ 1/2 := by linarith only [s,t,l]
  have a : 0 < β := by unfold β; positivity
  obtain ⟨L,ll,lv,lo,lm,lg,lp⟩ := finite_adjust hp pl hh o eps h hh
    a.le k (by linarith only [s])
  have u := phase_plain_test v i j hp lv hh lo a.le (by linarith) lm
  have b : β / P^(parents A i).card = δ*P/2 := mul_div_cancel_right₀ _ (pow_pos hp _).ne'
  have y := pow_le_pow_of_le_one (div_nonneg (sub_nonneg.mpr lo) hp.le)
    (lg.trans (by linarith)) m
  rw [pow_one] at y
  rw [b] at u
  rw [le_div_iff₀ (by positivity)]
  by_contra! bad
  have d : 4*C ≤ ((parents A j).card:ℝ)*(β*(δ/2)) := by unfold β; linarith only [bad]
  have f := finite_low_price hp ll lp a.le eps d
  have nc := zero_le_one.trans c
  linarith only [u,f,z,mul_le_mul_of_nonneg_left (y.trans lg) nc,
    mul_le_mul_of_nonneg_left t nc]

theorem dichotomy_window (C : ℝ) :
    ∃ δ Q : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧ C*δ ≤ 1/8 ∧ 1/2 < Q ∧ Q < 1 ∧
      ∀ P : ℝ, 1/2 ≤ P → P ≤ Q → 2*P-1 ≤ δ*P/2 := by
  obtain ⟨n,l,k,_⟩ := overlap_margin C
  refine ⟨overlapMargin C,(1+overlapMargin C/8)/2,n,l,k,by linarith,by linarith,?_⟩
  intro P p q
  linarith only [q,mul_le_mul_of_nonneg_left p n.le,n]

theorem dichotomy_cost (r : ClusterRows A U W J i j)
    (hp : 0 < P) (pl : P ≤ 1) (c : 1 ≤ C) (n : 0 < δ)
    (l : δ ≤ 1/16) (z : C*δ ≤ 1/8) (w : 2*P-1 ≤ δ*P/2)
    (v : FiniteAt A 3 P C) :
    (W.card:ℝ)*P^U.card ≤ 4*C/(δ*P/2*(δ/2)) := by
  obtain ⟨t,ht⟩ := r.nonempty
  have y : parents A t = U := cluster_repeats r t ht
  have f : parents A j = W := by simp [r.rows,r.separate]
  rw [← y,← f]
  exact dichotomy_pressure hp pl c n l z w v (by rw [y,f,r.shared,card_singleton])

end FormalResearch.Discrete.Paths.Fan
