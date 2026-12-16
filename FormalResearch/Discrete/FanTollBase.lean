import FormalResearch.Discrete.FanTollGrowth

/-!
# An explicit exponential base at the first obstructed cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

def tollBase (x : ℝ) := 1 + 1/(2*(x+1)*(x^2-1))

theorem toll_base_one {x : ℝ} (e : 2 ≤ x) : 1 < tollBase x := by
  have w : 0 < x^2-1 := by nlinarith only [e]
  have j : 0 < x := by linarith
  exact lt_add_of_pos_right _ (by positivity)

theorem toll_rate_row {x : ℝ} (e : 2 ≤ x) (t : β = 1/(2*x*(x+1))) :
    tollBase x*(β+(1-β)/(x+1)) ≤ 1/x := by
  subst β
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le e
  unfold tollBase
  rw [show (2+y)^2-1 = y^2+4*y+3 by ring]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem toll_rate_col {x : ℝ} (e : 2 ≤ x) (t : β = 1/(2*x*(x+1)))
    (m : β*h+(1-β)*(1-h+h/(x+1)) = 1/2) :
    tollBase x*(1-h+h/(x+1)) = 1/2 := by
  have z : 0 < x := by linarith
  have l : 0 < x^2-1 := by nlinarith only [e]
  have j : tollBase x*(1-h+h/(x+1))-1/2 =
      x^2/(x^2-1)*(β*h+(1-β)*(1-h+h/(x+1))-1/2) := by
    rw [t,tollBase]
    field_simp
    ring
  rw [m,sub_self,mul_zero] at j
  exact sub_eq_zero.mp j

theorem toll_rate_ingredients {x : ℝ} (e : 2 ≤ x) :
    ∃ h β : ℝ, 1/2 < h ∧ h < 1 ∧ 0 < β ∧ β < 1 ∧
       β*h+(1-β)*(1-h+h/(x+1)) = 1/2 ∧
       tollBase x*(β+(1-β)/(x+1)) ≤ 1/x ∧ tollBase x*(1-h+h/(x+1)) = 1/2 := by
  have z : 0 < x := by linarith
  have a : 1/x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) e
  have b : 1/(x+1)<1/x := one_div_lt_one_div_of_lt z (by linarith)
  obtain ⟨h,β,u,v,j,k,_,_,m,t,_⟩ := game_parameters (by norm_num) a (by positivity) b
    (by norm_num; positivity)
  have w : β = 1/(2*x*(x+1)) := by
    rw [t,min_eq_left (by linarith only [a,show 0 < 1/(x+1) by positivity])]
    field_simp
    ring
  simp only [← mul_div_assoc,mul_one] at m
  exact ⟨h,β,u,v,j,k,m,toll_rate_row e w,toll_rate_col e w m⟩

end FormalResearch.Discrete.Paths.Fan
