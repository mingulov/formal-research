import FormalResearch.Discrete.FanDeficit

/-!
# The complete bipartite rate

For every fixed positive number s of earlier vertices, the worst
loss on K_{s,d} is within an explicit s-dependent factor of the
one-center star constant. The same lower bound applies to a repeated
row inside a larger pattern.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E} {U J : Finset I} {C : ℝ}

theorem repeated_control (h : Universal A C) (r : Repeats A U J) (ne : J.Nonempty)
    (a : 1 ≤ U.card) (b : U.card ≤ k) {m : ℕ} (e : k ≤ m) :
    (1/2:ℝ)^k ≤ C * ((k:ℝ)^2*shortfall m + (1-shortfall m)^J.card) := by
  have n : 0 < m := by omega
  have : NeZero m := ⟨n.ne'⟩
  have f : (1/2:ℝ)^U.card ≤ C * ((U.card:ℝ)^2*shortfall m + (1-shortfall m)^J.card) := by
    rcases a.eq_or_lt with g|g
    · exact repeated_single h r ne g.symm n
    · exact repeated_many h r ne g (b.trans e)
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) b).trans (f.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr b) _) (shortfall_pos n).le) _)
    (zero_le_one.trans (universal_ge h))

theorem mesh {w : ℝ} (p : 0 < w) (a : 1 ≤ k) :
    1 ≤ 2*(k:ℝ)*w ∨ ∃ m : ℕ, k ≤ m ∧ w ≤ shortfall m ∧ shortfall m ≤ 2*w := by
  let x := 1/(2*w)
  let m := ⌊x⌋₊
  have lo : (m:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hi : x < m+1 := Nat.lt_floor_add_one _
  unfold x at lo hi
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  by_cases b : k ≤ m
  · have g : (1:ℝ) ≤ m := by exact_mod_cast a.trans b
    have z : 0 < 2*(m:ℝ) := by linarith
    refine Or.inr ⟨m,b,?_,?_⟩
    · rw [shortfall,le_div_iff₀ z]
      linarith
    · rw [shortfall,div_le_iff₀ z]
      nlinarith
  · have g : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    exact Or.inl (by nlinarith)

def rectFactor (k : ℕ) := (2:ℝ)^k * (2*(k:ℝ)^2)

theorem repeated_rate (h : Universal A C) (r : Repeats A U J)
    (a : 1 ≤ U.card) (b : U.card ≤ k) (t : 2 ≤ J.card) :
    loss J.card ≤ rectFactor k * C := by
  have n : 1 ≤ k := a.trans b
  have z : (1:ℝ) ≤ k := by exact_mod_cast n
  have u := universal_ge h
  have c := zero_le_one.trans u
  obtain ⟨g,f,_⟩ := corner_spec t
  have v := (retained_spec t).1
  have nz : 1 ≤ (k:ℝ)^2 := one_le_pow₀ z
  have key : (1/2:ℝ)^k ≤ C * (2*(k:ℝ)^2 * retained J.card) := by
    rcases mesh (sub_pos.mpr f) n with m|⟨m,hk,lo,hi⟩
    · have e : 1 ≤ 2*(k:ℝ)^2 * retained J.card := by
        have l : 1-corner J.card ≤ retained J.card := le_add_of_nonneg_right (pow_nonneg g.le _)
        nlinarith only [m,mul_le_mul_of_nonneg_left l (show 0 ≤ 2*(k:ℝ) by positivity),
          mul_nonneg (show 0 ≤ (k:ℝ)^2-k by nlinarith) v.le]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (one_le_mul_of_one_le_of_one_le u e)
    · have q := repeated_control h r (card_pos.mp (by omega)) a b hk
      have j : 0 ≤ 1 - shortfall m := by linarith [shortfall_half (show 0 < m by omega)]
      have w := pow_le_pow_left₀ j (show 1-shortfall m ≤ corner J.card by linarith) J.card
      refine q.trans (mul_le_mul_of_nonneg_left ?_ c)
      unfold retained
      nlinarith only [w,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (k:ℝ)^2),
        mul_nonneg (show 0 ≤ 2*(k:ℝ)^2-1 by linarith) (pow_nonneg g.le J.card)]
  rw [one_div,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at key
  rw [loss,inv_le_iff_one_le_mul₀ v,rectFactor]
  linarith only [key]

theorem rectangle_rate (r : Rectangle A U J) (t : 2 ≤ J.card) :
    Universal A (loss J.card) ∧ ∀ C, Universal A C → loss J.card ≤ rectFactor U.card * C :=
  ⟨rect_upper r t,fun _ h =>
    repeated_rate h (fun j hj => by rw [r.2.2,if_pos hj]) (card_pos.mpr r.1) le_rfl t⟩

end FormalResearch.Discrete.Paths.Fan
