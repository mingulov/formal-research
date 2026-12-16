import FormalResearch.Discrete.FanGaugeProfile

/-!
# Every ternary factor dominates the closed profile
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

theorem gauge_one (r : ClusterRows A U W J i j) (g : FiniteAt A 3 (1/2) C) :
    1 ≤ C := by
  have t := gauge_test r (by norm_num) (L:=1/2) (h:=1/2) (β:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) g
  have j := card_pos.mpr r.nonempty
  norm_num [zero_pow j.ne'] at t
  exact t

theorem gauge_required (r : ClusterRows A U W J i j) (g : FiniteAt A 3 (1/2) C) :
    gaugeFactor U.card W.card J.card ≤ 16*C := by
  have l := gauge_one r g
  have cp := zero_lt_one.trans_le l
  let t := gaugeLoad U.card W.card
  have n : 1 ≤ t := le_max_left _ _
  have q := card_pos.mpr r.nonempty
  obtain ⟨p,h,_⟩ := gauge_index n
  obtain ⟨s,f,d,e,_⟩ := gauge_split q p
  unfold gaugeFactor
  change (gaugeIndex t)^((J.card:ℝ)/(J.card+1)) ≤ _
  rw [d]
  by_contra! bad
  have z : C < s^J.card := by linarith only [bad,cp]
  have a := zero_lt_one.trans_le f
  have u : C < t := calc
    C < s^J.card := z
    _ ≤ s^J.card*s := le_mul_of_one_le_right (by positivity) f
    _ = gaugeIndex t := e
    _ ≤ t := h
  let y := C^((J.card:ℝ)⁻¹)
  have b : 1 ≤ y := one_le_rpow l (by positivity)
  have k : y ≤ s := by
    have m := rpow_le_rpow cp.le z.le (by positivity : 0 ≤ (J.card:ℝ)⁻¹)
    rw [pow_rpow_inv_natCast a.le q.ne'] at m
    exact m
  have w := gauge_lower r b (rpow_inv_natCast_pow cp.le q.ne').symm g
  have i : (W.card:ℝ)*(1/2)^U.card = t := by
    unfold t gaugeLoad
    have j' : 1 < max (1:ℝ) ((W.card:ℝ)*(1/2)^U.card) := l.trans_lt u
    exact (max_eq_right (le_of_not_gt
      (fun h => j'.not_ge (max_le le_rfl h.le)))).symm
  rw [i] at w
  have v : 1+log C ≤ 1+log t := add_le_add_right (log_le_log cp u.le) _
  have o : 0 < 1+log t := by have := log_nonneg n;positivity
  have j' : gaugeIndex t*(1+log t)=t := div_mul_cancel₀ _ o.ne'
  rw [← e] at j'
  have r' := mul_le_mul (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 16*C))
    v (by have := log_nonneg l;positivity) (by positivity)
  linarith only [w,j',r',mul_lt_mul_of_pos_right bad (mul_pos a o)]

end FormalResearch.Discrete.Paths.Fan
