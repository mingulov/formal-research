import FormalResearch.Discrete.FanVariablePrice

/-!
# A finite Hölder step without division by null probabilities

The exponent is the number of varying faces, not the total number
of coordinates. The constant factor does not depend on the draw.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


omit [Fintype I] [DecidableEq I] in
theorem arithmetic_power {S : Finset I} (ne : 0 < S.card) {u : I → ℝ}
    (hu : ∀ i ∈ S, 0 ≤ u i) :
    (∏ i ∈ S, u i) ≤ ((∑ i ∈ S, u i) / S.card)^S.card := by
  by_cases e : (∏ i ∈ S, u i) = 0
  · rw [e]
    exact pow_nonneg (div_nonneg (sum_nonneg hu) (by positivity)) _
  have g : ∀ i ∈ S, 0 < u i := fun i h => (hu i h).lt_of_ne (prod_ne_zero_iff.mp e i h).symm
  let m := (∑ i ∈ S, u i) / S.card
  have b : 0 < m := div_pos (sum_pos g (card_pos.mp ne)) (by positivity)
  have f : (∑ i ∈ S, log (u i/m)) ≤ ∑ i ∈ S, (u i / m-1) :=
    sum_le_sum (fun i h => log_le_sub_one_of_pos (div_pos (g i h) b))
  have a : ∑ i ∈ S, (u i / m-1) = 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one,sub_eq_zero]
    exact (div_eq_iff b.ne').mpr (by unfold m; field_simp)
  rw [a,← Real.log_prod (fun i h => (div_pos (g i h) b).ne'),prod_div_distrib,prod_const] at f
  change _ ≤ m^S.card
  exact (div_le_one (by positivity : 0 < m^S.card)).mp
    ((Real.log_nonpos_iff (div_pos (prod_pos g) (by positivity)).le).mp f)

omit [Fintype I] [DecidableEq I] in
theorem holder_step (p : Law V) {S : Finset I} (ne : 0 < S.card) {c : ℝ} (hc : 0 ≤ c)
    {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {w : I → V → ℝ}
    (hw : ∀ i ∈ S, ∀ x, 0 ≤ w i x)
    (b : ∀ x, f x ^ S.card ≤ c * ∏ i ∈ S, w i x) :
    p.av f ^ S.card ≤ c * ∏ i ∈ S, p.av (w i) := by
  let B := ∏ i ∈ S, p.av (w i)
  by_cases e : p.av f = 0
  · rw [e,zero_pow ne.ne']
    exact mul_nonneg hc (prod_nonneg fun i h => av_nn _ (hw i h))
  obtain ⟨x,hx,z⟩ : ∃ x, 0 < p.p x ∧ 0 < f x := by
    by_contra! h
    apply e
    simpa only [Law.av_const] using p.av_congr (g:=fun _ => 0) (f:=f)
      (fun x hx => (h x hx).antisymm (hf x))
  have xp := (pow_pos z S.card).trans_le (b x)
  obtain ⟨cp,wp⟩ := (strict_mul hc (prod_nonneg fun i h => hw i h x)).mp xp
  have g (i : I) (h : i ∈ S) : 0 < p.av (w i) := by
    have q := (hw i h x).lt_of_ne (prod_ne_zero_iff.mp wp.ne' i h).symm
    exact (mul_pos hx q).trans_le
      (single_le_sum (f:=fun y => p.p y * w i y) (fun y _ => mul_nonneg (p.nn y) (hw i h y))
        (mem_univ x))
  have bp : 0 < B := prod_pos g
  let t := (c*B)^((S.card:ℝ)⁻¹)
  have pt : 0 < t := by unfold t; positivity
  have tp : t ^ S.card = c*B := Real.rpow_inv_natCast_pow (by positivity) ne.ne'
  let a (x : V) (i : I) := w i x / p.av (w i)
  have na (x : V) (i : I) (h : i ∈ S) : 0 ≤ a x i := div_nonneg (hw i h x) (g i h).le
  have bound (y : V) : f y ≤ t * ((∑ i ∈ S, a y i) / S.card) := by
    apply (pow_le_pow_iff_left₀ (hf y)
      (mul_nonneg pt.le (div_nonneg (sum_nonneg (na y)) (by positivity))) ne.ne').mp
    rw [mul_pow,tp]
    refine le_trans (b y) (le_trans ?_
      (mul_le_mul_of_nonneg_left (arithmetic_power ne (na y)) (by positivity)))
    unfold a
    rw [prod_div_distrib]
    change _ ≤ c * B * (_/B)
    rw [mul_assoc,mul_div_cancel₀ _ bp.ne']
  have av : p.av (fun x => (∑ i ∈ S, a x i) / S.card) = 1 := by
    have k (i : I) (hi : i ∈ S) : p.av (fun x => a x i) = 1 := by
      unfold a Law.av
      simp only [← mul_div_assoc,← sum_div]
      exact div_self (g i hi).ne'
    rw [show (fun x => (∑ i ∈ S, a x i) / S.card) =
      fun x => (S.card:ℝ)⁻¹ * ∑ i ∈ S, a x i by ext; rw [inv_mul_eq_div]]
    rw [Law.av_scale,av_sum,sum_congr rfl k,sum_const,nsmul_eq_mul,mul_one,inv_mul_cancel₀ (by positivity)]
  have l := p.av_le bound
  rw [Law.av_scale,av,mul_one] at l
  exact (pow_le_pow_left₀ (av_nn p hf) l _).trans_eq tp

end FormalResearch.Discrete.Paths.Fan
