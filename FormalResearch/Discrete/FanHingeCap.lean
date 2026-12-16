import FormalResearch.Discrete.FanHingeBaseline

/-!
# Bounding the mixed cap near the second threshold
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

def hingeUp (a : ℕ) (y : ℝ) := max (hingeBill a y) (max (exp 1) ((a:ℝ)^a))

theorem hinge_rise (v : 2 ≤ a) (p : 0 < y) (n : 0 < B)
    (t : 0 < T) (h : H=mesaRise a B T)
    (r : T ≤ exp 1*(B^a*exp (hingeGamma a y*q))) (i : 0 < q) :
    H ≤ a*(1+q) := by
  obtain ⟨z,_,j,_⟩ := hinge_gamma v p
  have g : T/B^a ≤ exp (1+hingeGamma a y*q) := by
    rw [exp_add,div_le_iff₀ (by positivity),mul_assoc,mul_comm _ (B^a)]
    exact r
  have f := log_le_log (by positivity) g
  rw [log_exp] at f
  rw [h,mesaRise]
  have k := mul_le_mul_of_nonneg_right j i.le
  rcases le_total (log (T/B^a)) 0 with o|o
  · rw [max_eq_left o]
    linarith only [z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) i.le]
  rw [max_eq_right o]
  linarith only [z,k,f]

theorem hinge_cap (v : 2 ≤ a) (k : 1 ≤ d) (p : 0 < y) (n : 0 < B)
    (t : 0 < T) (h : H=mesaRise a B T) (l : q^2 ≤ d)
    (r : T ≤ exp 1*(B^a*exp (hingeGamma a y*q))) :
    mesaCap a d L B T H ≤ hingeUp a y*(B^a*hingeShape a (hingeGamma a y) q) := by
  let Z := hingeShape a (hingeGamma a y) q
  have zp : 0 < Z := (hinge_shape v p k l rfl).1
  have x := mul_nonneg (pow_pos n a).le zp.le
  have c : mesaCap a d L B T H ≤ min T ((B*H)^a) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rcases le_or_gt q 0 with i|i
  · have u : exp 1 ≤ hingeUp a y := (le_max_left _ _).trans (le_max_right _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right u x)
    unfold Z hingeShape
    rw [if_pos i]
    exact c.trans ((min_le_left _ _).trans r)
  have u : (a:ℝ)^a ≤ hingeUp a y := (le_max_right _ _).trans (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right u x)
  have g := hinge_rise v p n t h r i
  have o := zero_lt_one.trans_le (mesa_rise h n t).1
  unfold Z hingeShape
  rw [if_neg i.not_ge,mul_left_comm,← mul_pow (a:ℝ),← mul_pow]
  exact c.trans ((min_le_right _ _).trans (pow_le_pow_left₀ (mul_pos n o).le
    (mul_le_mul_of_nonneg_left g n.le) a))

end FormalResearch.Discrete.Paths.Fan
