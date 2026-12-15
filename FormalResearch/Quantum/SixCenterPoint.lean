import FormalResearch.Quantum.SixSquareHGT

/-!
# The exact squared bias at half the entropy interval

Let z solve h(z)²=32. A rational enclosure serves only to sign
polynomial coefficients; no numerical root is used in the theorem.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def midpoint := pick (sqrt 32)

theorem midpoint_root : h midpoint = sqrt 32 :=
  (pick_spec (show 1 ≤ sqrt (32:ℝ) by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (show sqrt (32:ℝ) ≤ 32 by rw [Real.sqrt_le_iff]; norm_num)).2.2

theorem midpoint_square : h midpoint ^ 2 = 32 := by rw [midpoint_root,sq_sqrt (by norm_num)]

structure Middle (z : ℝ) : Prop where
  lo : 24795762/100000000 ≤ z
  hi : z ≤ 24795763/100000000
  eq : h z ^ 2 = 32

theorem middle : Middle midpoint := by
  have n : 0 ≤ midpoint := (pick_spec (show 1 ≤ sqrt (32:ℝ) by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (show sqrt (32:ℝ) ≤ 32 by rw [Real.sqrt_le_iff]; norm_num)).1
  refine ⟨?_,?_,midpoint_square⟩
  · rw [← h_compare (by norm_num) n,midpoint_root,Real.le_sqrt (h_pos (by norm_num)).le (by norm_num)]
    norm_num [h]
  · rw [← h_compare n (by norm_num),midpoint_root,Real.sqrt_le_iff]
    norm_num [h]

variable {z : ℝ}

theorem Middle.pos (a : Middle z) : 0 < z := by linarith [a.lo]

theorem Middle.quarter (a : Middle z) : z < 1/4 := by linarith [a.hi]

theorem Middle.width_pos (a : Middle z) : 0 < width z :=
  mul_pos a.pos (by linarith [a.hi])

theorem Middle.power_lo (a : Middle z) (n : ℕ) :
    (24795762/100000000 : ℝ)^n ≤ z^n :=
  pow_le_pow_left₀ (by norm_num) a.lo n

theorem Middle.power_hi (a : Middle z) (n : ℕ) :
    z^n ≤ (24795763/100000000 : ℝ)^n :=
  pow_le_pow_left₀ a.pos.le a.hi n

def gap5 (l : Offset) (W : ℝ) := 120*W-240*l.a+8*l.b-45*l.c-3*l.d+45*l.e+3*l.f

def radius (l : Offset) (W z : ℝ) :=
  W*(30*l.a+2*z*l.b)-energy l-l.d*gap5 l W/1000000

theorem Side.gap5 {t : ℝ} (s : Side A B (h t)) :
    Six.gap5 (delta (portrait A B) t) (width t) = 60*g₅ A B := by
  have f := delta_recover (portrait A B) t s.norm s.portrait_cost
  have k : g₅ A B = (portrait A B).v+(portrait A B).w-(portrait A B).y-(portrait A B).z := rfl
  rw [k]
  conv_rhs => rw [← f]
  simp only [spread,Six.gap5,width]
  ring

end FormalResearch.Quantum.Renyi.Lower.Six
