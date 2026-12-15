import FormalResearch.Discrete.FanJumpCurve

/-!
# Integer multiplicities and a finite error bound

The deficit C−L is bounded explicitly. Its cost after taking
any power k is controlled by one tangent inequality at one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {n N H S C T L : ℝ} {k : ℕ}

theorem jump_room (h : 1 ≤ H) (t : 1 ≤ T) (s : T ≤ S) (c : H + S = C) (v : 0 ≤ N)
    (b : (N+1)*C^2 ≤ n) :
    let L := jumpMean n N H S C T
    JumpRoom n N H S C T L ∧ 1-(N+1)*C/n ≤ L/C := by
  intro L
  have a : 2 ≤ C := by linarith
  have x : 0 < C := by linarith
  have p : 0 < n := lt_of_lt_of_le (by positivity) b
  have r : 2*C+N*C ≤ n := by
    refine le_trans ?_ b
    linarith only [mul_le_mul_of_nonneg_right a x.le,
      mul_le_mul_of_nonneg_left (show C ≤ C^2 by nlinarith only [a]) v]
  have z : 0 ≤ H*S+N*C*(S-T) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg v x.le) (sub_nonneg.mpr s))
  have g : H*S+N*C*(S-T) ≤ (N+1)*C^2 := by
    have e : H*S ≤ C*C := mul_le_mul (by linarith) (by linarith) (by linarith) x.le
    linarith only [e,mul_le_mul_of_nonneg_left (show S-T ≤ C by linarith) (mul_nonneg v x.le)]
  have l : C-1 ≤ L := sub_le_sub_left ((div_le_one p).mpr (g.trans b)) _
  have u : L ≤ C := sub_le_self _ (div_nonneg z p.le)
  have f : N*T ≤ N*C := mul_le_mul_of_nonneg_left (by linarith) v
  have w := mul_nonneg v x.le
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, u,
    by linarith, by linarith⟩,?_⟩
  rw [le_div_iff₀ x]
  unfold L jumpMean
  field_simp
  linarith only [g]

theorem jump_mean_power (k : ℕ) (z : 0 ≤ L/C) (l : 1-(N+1)*C/n ≤ L/C) :
    1-k*((N+1)*C/n) ≤ (L/C)^k := by
  have a := tangent zero_le_one z k
  rw [one_pow,one_pow,mul_one] at a
  linarith only [a,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem jump_curve_scale (h : 0 ≤ H) (v : 0 < L) (u : L ≤ C) (g : 1 ≤ k)
    (T S N : ℝ) :
    (L/C)^k * jumpCurve N H S T L k ≤ jumpCurve N H S T C k := by
  have a := v.trans_le u
  have b := pow_le_pow_of_le_one (div_pos v a).le ((div_le_one a).mpr u) g
  rw [pow_one] at b
  have f (y : ℝ) : (L/C)*(y/L) = y/C := by field_simp
  rw [jumpCurve,jumpCurve,mul_add,mul_add,mul_left_comm _ N,← mul_pow,← mul_pow,f,f]
  exact add_le_add_left (add_le_add_left
    ((mul_le_mul_of_nonneg_right b (div_nonneg h v.le)).trans_eq (f _)) _) _

end FormalResearch.Discrete.Paths.Fan
