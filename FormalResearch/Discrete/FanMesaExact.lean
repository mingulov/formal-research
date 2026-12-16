import FormalResearch.Discrete.FanMesaLower

/-!
# A closed finite order formula at the last fixed-safe alphabet
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

def mesaDown (a : ℕ) := mesaConstant a (((1/2)^a)/4)*saddleLoss a (2^a-1)
def mesaUp (a : ℕ) := saddleConstant a (2^a-1)*4^a

theorem mesa_lower (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) :
    mesaFactor a b d ≤ mesaConstant a (((1/2)^a)/4) * saddleEnvelope a b d := by
  have f := saddle_realized v w k
  have m' : 2^a-1+1=(2:ℕ)^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  exact max_le (f.2.1.trans (le_mul_of_one_le_left (zero_le_one.trans f.1)
    (le_max_left _ _))) (mesa_lower_cap v w k m' rfl rfl f)

theorem mesa_down (a : ℕ) : 0 < mesaDown a :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<16) (le_max_left _ _))

/-- A closed expression, up to short-width constants, valid
uniformly in both the long width and the number of copies. -/
theorem mesa_exact (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    mesaFactor a b d/mesaDown a ≤ cliffValue a b d o ∧
      cliffValue a b d o ≤ mesaUp a*mesaFactor a b d := by
  obtain ⟨l,h⟩ := saddle_exact v w k o
  have p : 0 < saddleLoss a (2^a-1) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<16) (le_max_left _ _)
  have q := zero_lt_one.trans_le (saddle_realized v w k).1
  have t := pos_of_mul_pos_left ((cliff_positive v w k o).trans_le h) q.le
  constructor
  · rw [div_le_iff₀ (mesa_down _),mesaDown]
    rw [div_le_iff₀ p] at l
    apply (mesa_lower v w k).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (zero_le_one.trans (le_max_left _ _))
  rw [mesaUp,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (mesa_upper v w k) t.le)

end FormalResearch.Discrete.Paths.Fan
