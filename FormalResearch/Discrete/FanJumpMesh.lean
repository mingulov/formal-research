import FormalResearch.Discrete.FanJumpLog

/-!
# Integer choices just above a target ratio

For a fixed gap h choose q>exp(−s) and u<1 so that the limit of
the comparison test beats the desired strict threshold.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s u q y : ℝ} {C S T d h : ℕ}

def gridTag (q : ℝ) (C : ℕ) := ⌊q*C⌋₊+1

theorem grid_tag_above (z : 0 < C) (q : ℝ) : q < gridTag q C/(C:ℝ) := by
  rw [lt_div_iff₀ (by positivity : 0 < (C:ℝ)),gridTag,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem grid_tag_limit (x : 0 ≤ q) :
    Tendsto (fun C : ℕ => gridTag q C/(C:ℝ)) atTop (𝓝 q) := by
  have g : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t := ((tendsto_nat_floor_mul_div_atTop x).comp g).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop g)
  rw [add_zero] at t
  exact t.congr fun n => by simp [Function.comp,gridTag,add_div]

theorem grid_main_limit :
    Tendsto (fun C : ℕ => ((C-1:ℕ):ℝ)/(C:ℝ)) atTop (𝓝 1) := by
  have g : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop g)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n a
  rw [Nat.cast_sub a,Nat.cast_one,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem jump_mesh (x : 0 < s) (w : y < exp (h*s)) :
    ∃ C S T : ℕ, 1 ≤ T ∧ T ≤ S ∧ S < C ∧ exp (-s) < T/(C:ℝ) ∧
      y*(1-S/(C:ℝ)+(T/(C:ℝ))^h) < 1 := by
  have p := exp_pos (-s)
  have f := grid_tag_limit p.le
  have a : y * (exp (-s))^h < 1 := by
    rw [← exp_nat_mul,mul_neg,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    exact w
  have z := (tendsto_const_nhds (x:=y)).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).sub grid_main_limit).add (f.pow h))
  rw [sub_self,zero_add] at z
  have L : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr x)
  obtain ⟨C,c,b,m⟩ := ((eventually_gt_atTop 0).and
    ((f.eventually_lt_const L).and (z.eventually_lt_const a))).exists
  have g : gridTag (exp (-s)) C < C := Nat.cast_lt.mp ((div_lt_one (by positivity)).mp b)
  exact ⟨C,C-1,gridTag (exp (-s)) C,by unfold gridTag; omega,by omega,by omega,
    grid_tag_above c _,m⟩

theorem jump_test_limit (a : 0 ≤ u) (b : u < 1) (z : 0 ≤ q) (l : q < 1) (h : ℕ) :
    Tendsto (fun d => jumpTest u q d (d+h)) atTop (𝓝 (1-u+q^h)) := by
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one a b).comp (tendsto_add_atTop_nat h)
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one z l).comp (tendsto_add_atTop_nat h)
  have m := ((tendsto_const_nhds (x:=1-u)).add f).add ((tendsto_const_nhds (x:=q^h)).add g)
  simpa only [add_zero,jumpTest,Function.comp_def,Nat.add_sub_cancel_left] using m

end FormalResearch.Discrete.Paths.Fan
