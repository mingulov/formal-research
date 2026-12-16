import FormalResearch.Discrete.FanJumpSpace

/-!
# The full exponential-width transition

Every fixed positive gap h has limiting maximum exp(hs) at
log n / d → s. In the lower example every smaller star up to d
is free. Superexponential widths give unbounded jumps.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s y : ℝ} {h : ℕ} {X : ℕ → Type} [∀ d, Fintype (X d)] [∀ d, Nontrivial (X d)]

theorem free_exponential (x : 0 < s)
    (v : ∀ a < s, ∀ᶠ d in atTop, a < log (Fintype.card (X d))/(d:ℝ))
    (l : y < exp (h*s)) :
    ∀ᶠ d in atTop, FreeJump (X d) d (d+h) y := by
  obtain ⟨C,S,T,t,b,c,m,w⟩ := jump_mesh x l
  let q := T/(C:ℝ)
  let u := S/(C:ℝ)
  have f : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  have g : 0 < q := (exp_pos _).trans m
  have a : u < 1 := (div_lt_one f).mpr (by exact_mod_cast c)
  have r : q < 1 := (div_lt_one f).mpr (by exact_mod_cast b.trans_lt c)
  obtain ⟨i,j⟩ := jump_space (fun d => show 0 < (Fintype.card (X d):ℝ) by positivity)
    v g r m C h
  have z := (jump_test_limit (show 0 ≤ u by unfold u; positivity) a g.le r h).const_mul y
  filter_upwards [i,z.eventually_lt j w,eventually_ge_atTop 2] with d i' w' hd
  exact jump_free (u:=u) (q:=q) (X d) hd (Nat.le_add_right _ _) t b c rfl rfl i' w'

theorem peak_growth (a : Tendsto (fun d => log (Fintype.card (X d))/(d:ℝ)) atTop (𝓝 s))
    (h : ℕ) :
    Tendsto (fun d => peakRatio (X d) d (d+h)) atTop (𝓝 (exp (h*s))) := by
  refine tendsto_order.mpr ⟨?_,fun _ l => peak_upper_limit a h l⟩
  intro y l
  by_cases x : 0 < s
  · exact (free_exponential x (fun _ z => a.eventually (lt_mem_nhds z)) l).mono
      fun _ b => jump_below_peak b
  have m : exp ((h:ℝ)*s) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp x))
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact l.trans_le (m.trans (peak_upper (X d) hd (Nat.le_add_right _ _)).1)

theorem peak_superexponential (a : Tendsto
    (fun d => log (Fintype.card (X d))/(d:ℝ)) atTop atTop) (b : 1 ≤ h) :
    Tendsto (fun d => peakRatio (X d) d (d+h)) atTop atTop := by
  apply tendsto_atTop.2
  intro y
  let s := |y|+1
  have z : 1 ≤ (h:ℝ) := by exact_mod_cast b
  have g : 0 < s := by unfold s; positivity
  have t : y < exp (h*s) := by
    have l := le_mul_of_one_le_left g.le z
    linarith only [l,add_one_le_exp ((h:ℝ)*s),le_abs_self y,show s = |y|+1 from rfl]
  exact (free_exponential (X:=X) g (fun q _ => a.eventually_gt_atTop q) t).mono
    fun _ e => (jump_below_peak e).le

end FormalResearch.Discrete.Paths.Fan
