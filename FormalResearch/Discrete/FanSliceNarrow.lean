import FormalResearch.Discrete.FanSliceGrid

/-!
# In a sufficiently narrow cone only the first degree change wins

All larger jumps start too far along the exponentially decaying
tail. The sufficient inequalities are uniform in the budget.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}

def sliceRoom (n : ℝ) (e : ℕ) :=
  stepRoom n e ∧ 2*widthQ n^(e-1)*(1+tailLoad n e) < 1

theorem slice_long (v : 2 ≤ n) (s : sliceRoom n e) (g : 1 ≤ j)
    (b : e+(e-1)*j ≤ D) :
    widthBound n D / widthBound n (D+(j+1)) - 1 < stepGain n e := by
  have l : 1 ≤ n := by linarith
  have t := (width_log v).1
  have u := (width_range l).2.1
  have a : 0 < n-1 := by linarith
  have z := sub_pos.mpr u
  have r : 0 < tailLoad n e := mul_pos a (pow_pos t _)
  have w : 2*widthQ n^(e-1) ≤ 1 := (le_mul_of_one_le_right
    (by positivity : 0 ≤ 2*widthQ n^(e-1)) (le_add_of_nonneg_right r.le)).trans s.2.le
  have c := slice_decay (pow_nonneg t.le _) w g
  have f : widthQ n^D*((j:ℝ)+1) ≤ widthQ n^e*(2*widthQ n^(e-1)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t.le u.le b)
      (by positivity : 0 ≤ (j:ℝ)+1)).trans ?_
    rw [pow_add,pow_mul,mul_assoc,mul_comm (_^j)]
    exact mul_le_mul_of_nonneg_left c (pow_nonneg t.le _)
  have k : 2*widthQ n^(e-1)*(1+(n-1)*widthQ n^(e+1)) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one t.le u.le (Nat.le_succ e)) a.le) _) (by positivity)) s.2
  refine (slice_hole_upper v D (j+1)).trans_lt ?_
  rw [Nat.cast_add,Nat.cast_one,stepGain,lt_div_iff₀ (by positivity)]
  have p := mul_le_mul_of_nonneg_right f (show 0 ≤ (n-1)*(1-widthQ n)*
    (1+(n-1)*widthQ n^(e+1)) by positivity)
  have o := mul_lt_mul_of_pos_left k (show 0 < (n-1)*widthQ n^e*(1-widthQ n) by positivity)
  linarith only [p,o]

theorem slice_first (v : 2 ≤ n) (s : sliceRoom n e) (b : e < D) :
    widthBound n D / widthBound n (D+1) - 1 < stepGain n e := by
  have t := (width_log v).1
  have u := (width_range (by linarith : 1 ≤ n)).2.1
  have a : 0 < n-1 := by linarith
  have p : widthQ n^D < widthQ n^e := by
    refine (pow_le_pow_of_le_one t.le u.le (show e+1 ≤ D from b)).trans_lt ?_
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos t _) u
  have r := mul_lt_mul_of_pos_left p a
  have f := mul_lt_mul_of_pos_right r (sub_pos.mpr u)
  rw [← step_gain_identity v (step_room_mono v s.1 b.le),add_sub_cancel_left,
    stepGain,stepGain,div_lt_div_iff₀ (by positivity) (by positivity),pow_succ,pow_succ]
  linarith only [f]

end FormalResearch.Discrete.Paths.Fan
