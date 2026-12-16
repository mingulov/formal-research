import FormalResearch.Discrete.FanCover

/-!
# A finite two-letter family forcing the sharp loss

The relation excludes only (false,false). An exact edge density P
is achieved with one rare center type and one rare leaf type.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

variable {x u C : ℝ}

def coin (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : Law Bool where
  p i := if i then x else 1-x
  nn i := by cases i <;> simp [a,b]
  total := by simp

theorem coin_density {y : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (f : y ≤ 1) :
    density (coin x a b) (coin y c f) relation = x+(1-x)*y := by
  simp [density,Law.av,Law.mass,relation,coin]

def Binary (t d : ℕ) (C : ℝ) :=
  ∀ (p q : Law Bool), 0 < density p q relation → Feasible t d p q relation C

theorem binary_pay (b : Binary t d C) (a : 0 < x) (h : x ≤ 1)
    (u₀ : 0 < u) (u₁ : u < 1) :
    1 ≤ C * ((1-u)/(1-u*x)+u^d)^t := by
  have n : u*x < 1 := (mul_le_of_le_one_right u₀.le h).trans_lt u₁
  have m : 0 < 1-u*x := sub_pos.mpr n
  let w := x*(1-u)/(1-u*x)
  have f : 0 ≤ w := div_nonneg (mul_nonneg a.le (sub_nonneg.mpr u₁.le)) m.le
  have g : w ≤ 1 := (div_le_iff₀ m).mpr (by linarith)
  let p := coin w f g
  let q := coin (u*x) (mul_nonneg u₀.le a.le) n.le
  have e : density p q relation = x := by
    rw [coin_density]
    have fact : w*(1-u*x)=x*(1-u) := div_mul_cancel₀ _ m.ne'
    linarith only [fact]
  have hp : 0 < density p q relation := by rwa [e]
  have z := pay_cover hp (b p q hp)
  rw [e,show p.p true = w from rfl,show q.p true = u*x from rfl,
    mul_div_cancel_right₀ _ a.ne',show w/x = (1-u)/(1-u*x) by unfold w; field_simp] at z
  exact z

theorem concrete (h : Binary t 2 C) : ((12:ℝ)/11)^t ≤ C := by
  have q := binary_pay h (x:=1/2) (u:=1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (1-(1:ℝ)/2)/(1-1/2*(1/2))+(1/2)^2 = (12/11:ℝ)⁻¹ by norm_num,
    inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at q
  exact q

theorem no_unit_cap (h : 0 < t) : ¬ Binary t 2 1 := by
  intro b
  exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 12/11) h.ne').not_ge (concrete b)

end FormalResearch.Discrete.Paths.Fan
