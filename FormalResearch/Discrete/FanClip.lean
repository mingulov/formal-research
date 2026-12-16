import FormalResearch.Discrete.PathRows
import FormalResearch.Discrete.ClockCollisions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The optimal clipping constant

For d ≥ 2 the graph of min(x,x^d) lies above the slope-one
tangent to the power curve. The intercept controls all cylinders.
No sampling or regularity hypotheses enter this calculation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def corner (d : ℕ) := (1/(d:ℝ)) ^ (1/((d-1:ℕ):ℝ))
def retained (d : ℕ) := 1 - corner d + (corner d)^d
def loss (d : ℕ) := (retained d)⁻¹
def clip (d : ℕ) (x : ℝ) := min x (x^d)

theorem corner_spec (h : 2 ≤ d) :
    0 < corner d ∧ corner d < 1 ∧ (d:ℝ)*(corner d)^(d-1) = 1 := by
  have n : (0:ℝ) < d := by positivity
  have m : (0:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
  have g : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold corner
  refine ⟨by positivity,Real.rpow_lt_one (by positivity)
    ((div_lt_iff₀ n).mpr (by linarith)) (by positivity),?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ m.ne',Real.rpow_one]
  field_simp

theorem retained_spec (h : 2 ≤ d) : 0 < retained d ∧ retained d ≤ 1 := by
  obtain ⟨p,q,_⟩ := corner_spec h
  have t := pow_le_pow_of_le_one p.le q.le (show 1 ≤ d by omega)
  unfold retained
  exact ⟨add_pos (sub_pos.mpr q) (by positivity),by rw [pow_one] at t; linarith⟩

theorem loss_ge (h : 2 ≤ d) : 1 ≤ loss d :=
  (one_le_inv₀ (retained_spec h).1).mpr (retained_spec h).2

theorem tangent {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (n : ℕ) :
    (n:ℝ)*u^(n-1)*(x-u) ≤ x^n - u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one,Nat.cast_succ] at ih ⊢
      have g := mul_le_mul_of_nonneg_left ih hx
      have k := mul_nonneg (show 0 ≤ ((m:ℝ)+1)*u^m by positivity) (sq_nonneg (x-u))
      simp only [pow_succ] at g ⊢
      linarith only [g,k]

theorem clip_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ clip d x :=
  le_min hx (pow_nonneg hx _)

theorem clip_le {x : ℝ} (hx : 0 ≤ x) (a : 1 ≤ k) (b : k ≤ d) :
    clip d x ≤ x^k := by
  rcases le_total x 1 with h|h
  · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hx h b)
  · exact (min_le_left _ _).trans (by simpa using pow_le_pow_right₀ h a)

theorem clip_floor {x : ℝ} (h : 2 ≤ d) (hx : 0 ≤ x) :
    x-1+retained d ≤ clip d x := by
  obtain ⟨g,_,t⟩ := corner_spec h
  have l := tangent g.le hx d
  rw [t,one_mul] at l
  exact le_min (by linarith [(retained_spec h).2]) (by unfold retained; linarith)

end FormalResearch.Discrete.Paths.Fan
