import FormalResearch.Quantum.SevenLiftOrder

/-!
# Certified homogeneous order-seven lifts

The uniform component error is z(1−z)/(5·10⁸),
where z is the projective parameter 4t/(1+3t).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

variable {t x v : ℝ} {i : ℕ}

theorem ChartRange.lift_error (a : ChartRange t x) (q : Pair t v) (b : i ≤ 8) :
    500000000*(1+x)^2*|shade x i-shade x 0*liftAt t v i| ≤ x*shade x 0 := by
  have g := shade_pos a.axis
  have p := a.axis
  rcases Nat.eq_zero_or_pos i with rfl|e
  · simp only [liftAt,mul_one,sub_self,abs_zero,mul_zero]
    positivity
  have h := a.raw_error (Or.inl rfl) e b
  have j := a.raw_error (Or.inr rfl) e b
  rw [val_neg,val_num] at h
  rw [val_num] at j
  norm_num at h j
  have l := a.lift_order q e b
  have f : 0 ≤ 500000000*(1+x)^2 := by positivity
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l.1 g.le) f
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l.2 g.le) f
  rw [← abs_of_nonneg f,← abs_mul,abs_le]
  constructor <;> linarith only [h,j,d,u]

theorem ChartRange.lift_size (a : ChartRange t x) (q : Pair t v) (b : i ≤ 8) :
    |liftAt t v i| ≤ 13 := by
  have h := a.lift_error q b
  have g := shade_pos a.axis
  have f := shade_size a.axis b
  have u := mul_le_mul_of_nonneg_right f (sq_nonneg (1+x))
  have z := abs_sub_abs_le_abs_sub (shade x 0*liftAt t v i) (shade x i)
  rw [abs_sub_comm,abs_mul,abs_of_pos g] at z
  have y := mul_le_mul_of_nonneg_left z (sq_nonneg (1+x))
  have l : 0 < shade x 0*(1+x)^2 := mul_pos g (pow_pos (by linarith [a.axis]) _)
  have w : x*shade x 0 ≤ (1+x)^2*shade x 0 :=
    mul_le_mul_of_nonneg_right (by nlinarith [a.axis]) g.le
  apply le_of_mul_le_mul_left _ l
  linarith only [h,u,y,w]

set_option maxHeartbeats 6000000 in
theorem chart_eval (p q : Tile) (x y : ℝ) (g : 0 < val x y q) (b : i ≤ 8) :
    val x y (chart p q i) =
      val x y q^12 * shade (val x y p/val x y q) i := by
  interval_cases i <;> simp only [shade,chartX,chart,val_add,val_sub,val_mul,val_pow,val_X]
  all_goals
    repeat rw [val_num]
    norm_num
    field_simp

structure ChartData (t v x y : ℝ) (p q : Tile) : Prop where
  pos : 0 < val x y (chart p q 0)
  size : ∀ i, i ≤ 8 → |liftAt t v i| ≤ 13
  approx : ∀ i, i ≤ 8 → |val x y (chart p q i)| ≤ 13 * val x y (chart p q 0)
  accurate : ∀ i, i ≤ 8 → 500000000 * (val x y p+val x y q)^2 *
    |val x y (chart p q i)-val x y (chart p q 0)*liftAt t v i| ≤
      val x y p * val x y q * val x y (chart p q 0)

theorem chart_data {y : ℝ} {p q : Tile} (g : 0 < val x y q)
    (a : ChartRange t (val x y p/val x y q)) (s : Pair t v) : ChartData t v x y p q := by
  have f := shade_pos a.axis
  have n := pow_pos g 12
  refine ⟨?_,fun i h => a.lift_size s h,?_,?_⟩
  · rw [chart_eval p q x y g (by decide : 0 ≤ 8)]
    exact mul_pos n f
  · intro j h
    rw [chart_eval p q x y g h,chart_eval p q x y g (by decide : 0 ≤ 8),abs_mul,abs_of_pos n]
    have z := shade_size a.axis h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) n.le
  · intro j h
    rw [chart_eval p q x y g h,chart_eval p q x y g (by decide : 0 ≤ 8),
      mul_assoc (val x y q^12),← mul_sub,abs_mul,abs_of_pos n]
    have z := a.lift_error s h
    have d := mul_le_mul_of_nonneg_left z (mul_pos n (pow_pos g 2)).le
    have e : (1+val x y p / val x y q)*val x y q = val x y p+val x y q := by
      rw [add_mul,div_mul_cancel₀ _ g.ne',one_mul,add_comm]
    have f : val x y p / val x y q * val x y q = val x y p := div_mul_cancel₀ _ g.ne'
    have h₁ := congrArg (fun u => u*val x y q^12*val x y q*shade (val x y p/val x y q) 0) f
    rw [← e]
    linarith only [d,h₁]

end FormalResearch.Quantum.Renyi.Lower.Seven
