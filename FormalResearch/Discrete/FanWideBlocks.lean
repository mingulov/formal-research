import FormalResearch.Discrete.FanWideUpper

/-!
# The same Boolean table at all degrees

One universal row, one distinguished diagonal entry and N other
diagonal entries. The alphabet does not grow with the scale used
in the real-valued independent priors.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

def wideMean (N : ℕ) (u q n : ℝ) :=
  jumpMean n N (1-u) u 1 q

theorem wide_mean (N : ℕ) (u q : ℝ) :
    Tendsto (wideMean N u q) atTop (𝓝 1) := by
  have g := ((tendsto_const_nhds (x:=(1-u)*u+N*1*(u-q))).div_atTop
    (show Tendsto (fun n : ℝ => n) atTop atTop from tendsto_id)).const_sub 1
  rw [sub_zero] at g
  exact g

theorem wide_room (N : ℕ) (p : 0 < q) (l : q ≤ u) (t : u < 1) :
    ∀ᶠ n : ℝ in atTop, JumpRoom n N (1-u) u 1 q (wideMean N u q n) := by
  have z := p.trans_le l
  have w := wide_mean N u q
  filter_upwards [w.eventually (lt_mem_nhds t),w.eventually (lt_mem_nhds
    (show 1-u < 1 by linarith)),eventually_ge_atTop ((N:ℝ)+2)] with n a b c
  have r : 1 < n := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have g : wideMean N u q n ≤ 1 := sub_le_self _ (div_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr t.le) z.le)
      (mul_nonneg (by positivity) (sub_nonneg.mpr l))) (zero_lt_one.trans r).le)
  refine ⟨z.trans a,g.trans_lt r,b.le,a.le,l.trans a.le,g,?_,?_⟩
  · have i := mul_le_of_le_one_right (Nat.cast_nonneg N : (0:ℝ) ≤ N) (l.trans t.le)
    linarith
  linarith

theorem wide_blocks (r : JumpRoom n N (1-u) u 1 q L) (p : 0 < q) (l : q ≤ u) (t : u < 1) :
    ∃ a : Fin 2 → Law (JumpLabel N), JumpBlocks a n (1-u) u 1 q := by
  have g := r.pos.trans r.small
  have y := sub_pos.mpr t
  have z := p.trans_le l
  have b := r.pos.trans_le r.mainSpace
  have f := r.pos.trans_le r.firstSpace
  let α : Law (JumpLabel N) := {
    p := jumpVector N ((1-u)/n) ((n-(1-u)-N*1)/n) (1/n)
    nn := by
      intro i
      rcases i with _|(_|_) <;> simp only [jumpVector] <;> positivity
    total := by rw [jump_sum,nsmul_eq_mul]; field_simp; ring
  }
  let β : Law (JumpLabel N) := {
    p := jumpVector N ((n-u-N*q)/n) (u/n) (q/n)
    nn := by
      intro i
      rcases i with _|(_|_) <;> simp only [jumpVector] <;> positivity
    total := by rw [jump_sum,nsmul_eq_mul]; field_simp; ring
  }
  exact ⟨sides α β,rfl,rfl⟩

theorem wide_sample (p : 0 < q) (l : q ≤ u) (t : u < 1)
    (r : JumpRoom n N (1-u) u 1 q (wideMean N u q n)) :
    ∃ a : Fin 2 → Law (JumpLabel N), 0 < Paths.density a (jumpTable N) ∧
      Paths.density a (jumpTable N) < 1 ∧
      ∀ j, 2 ≤ j → starMass j a (jumpTable N) =
        min 1 (jumpCurve N (1-u) u q (wideMean N u q n) j) := by
  obtain ⟨a,b⟩ := wide_blocks r p l t
  have y := r.pos.trans r.small
  have e := jump_density b y (by ring)
  exact ⟨a,e.trans_gt (div_pos r.pos y),e.trans_lt ((div_lt_one y).mpr r.small),
    fun _ g => jump_curve b r e g⟩

end FormalResearch.Discrete.Paths.Fan
