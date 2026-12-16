import FormalResearch.Discrete.PackedTowerBudget

/-!
# Vanishing and parity discounts in a lifted degree budget
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {u : Kˣ} {l b d : ℕ}

def roundPacket (b d : ℕ) := if Even b then 2*(d/2) else d

def towerCost (b d : ℕ) :=
  if roundPacket b d≤1 ∨ (roundPacket b d≤2 ∧ ∀ j : ℕ, ¬b ∣ 3^j+1)
    then 0 else roundPacket b d

theorem towerCost_le (b d : ℕ) : towerCost b d≤d := by
  unfold towerCost roundPacket
  split_ifs <;> omega

theorem towerCost_small (b : ℕ) (q : d≤1) : towerCost b d=0 := by
  apply if_pos
  left
  unfold roundPacket
  split <;> omega

theorem towerCost_even (z : Even b) (q : d≤3) : towerCost b d≤2 := by
  unfold towerCost roundPacket
  rw [if_pos z]
  split <;> omega

theorem packet_round (a : orderOf u=b) (t : 1≤b)
    {f : K → Trice} (p : Grade d f) : Grade (roundPacket b d) (packet u b f) := by
  unfold roundPacket
  split
  · next y =>
    by_cases h : d%2=0
    · exact grade_mono (packet_grade p _ _) (by omega)
    apply grade_reflect (a:=0) (grade_mono (packet_grade p _ _) (by omega))
    intro x
    rw [zero_sub,packet_even a t y,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  exact packet_grade p _ _

theorem packet_linear_zero (a : orderOf u=b) (e : 3*l=b+1)
    {f : K → Trice} (p : Grade 1 (packet u b f)) (x : K) : packet u b f x=0 := by
  have c : (u:K)-1≠0 := by
    intro w
    have v : u=1 := Units.ext (sub_eq_zero.mp w)
    rw [v,orderOf_one] at a
    omega
  let y := ((u:K)-1)⁻¹*x
  have r : y+x=(u:K)*y := by
    have z : ((u:K)-1)*y=x := mul_inv_cancel_left₀ c x
    rw [sub_mul,one_mul] at z
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp z).symm
  have w := p x 0 y
  rw [slide,slide,zero_add,packet_zero e,sub_zero,r,packet_step a,sub_self] at w
  exact w

end FormalResearch.Discrete.Tight.Packed
