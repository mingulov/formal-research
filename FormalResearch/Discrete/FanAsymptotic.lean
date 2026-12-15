import FormalResearch.Discrete.FanRectRate

/-!
# The precise growth of the clipping loss

Finite logarithmic bounds, followed by a squeeze. All logs are natural.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem corner_log (h : 2 ≤ d) :
    log d + ((d:ℝ)-1)*log (corner d) = 0 := by
  obtain ⟨g,_,e⟩ := corner_spec h
  have n : (0:ℝ) < d := by positivity
  have w := congrArg log e
  rwa [log_mul n.ne' (pow_pos g _).ne',log_pow,Nat.cast_sub (show 1 ≤ d by omega),
    Nat.cast_one,log_one] at w

theorem corner_mass (h : 2 ≤ d) : (d:ℝ)*corner d ^ d = corner d := by
  have e := (corner_spec h).2.2
  calc
    _ = (d:ℝ)*corner d ^ (d-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ = _ := by rw [pow_succ,← mul_assoc,e,one_mul]

theorem loss_bounds (h : 2 ≤ d) :
    ((d:ℝ)-1)/(log d + 1) ≤ loss d ∧ loss d * log d ≤ log d + d - 1 := by
  have n : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have f := log_pos n
  obtain ⟨a,b,_⟩ := corner_spec h
  have z := (retained_spec h).1
  have v := sub_pos.mpr n
  have k := corner_log h
  have w := corner_mass h
  constructor
  · rw [loss,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ z]
    unfold retained
    have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) v.le
    linarith only [w,k,g,b,pow_nonneg a.le d]
  · have g := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos a) a.le
    rw [mul_sub,mul_inv_cancel₀ a.ne'] at g
    have e := mul_le_mul_of_nonneg_left g v.le
    have x := congrArg (fun y : ℝ => y * corner d) k
    rw [loss,inv_mul_le_iff₀ z]
    unfold retained
    have y : 0 ≤ log d + d - 1 := by linarith
    linarith only [e,x,mul_nonneg (pow_nonneg a.le d) y]

theorem growth : Tendsto (fun n : ℕ => loss n * log n / n) atTop (𝓝 1) := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp a
  have u : Tendsto (fun n : ℕ => 1 - (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using a.inv_tendsto_atTop.const_sub 1
  have v : Tendsto (fun n : ℕ => 1 - (log n + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_atTop_add_const_right atTop 1
      (tendsto_log_atTop.comp a)).inv_tendsto_atTop.const_sub 1
  have low := u.mul v
  have high := b.add u
  rw [one_mul] at low
  rw [zero_add] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have f := log_pos p
    have q := (loss_bounds hn).1
    calc
      _ = ((n:ℝ)-1)/(log n+1)*log n/n := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q f.le) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine (div_le_div_of_nonneg_right (loss_bounds hn).2 (by positivity : 0 ≤ (n:ℝ))).trans_eq ?_
    field_simp
    ring

theorem growth_unbounded : Tendsto loss atTop atTop := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp a
  have z : Tendsto (fun n : ℕ => log n / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨b,?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (log_pos p) (by positivity)
  have v := growth.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp z)
  refine v.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have f := log_pos p
  dsimp only [Function.comp_apply]
  field_simp

end FormalResearch.Discrete.Paths.Fan
