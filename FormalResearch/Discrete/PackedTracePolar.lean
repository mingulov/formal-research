import FormalResearch.Discrete.PackedTraceFrobenius

/-!
# Polarization and adjoint scalars
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {q : K → Trice} {a : K}

def polar (q : K → Trice) (x y : K) := q (x+y)-q x-q y

theorem polar_swap (q : K → Trice) (x y : K) : polar q x y=polar q y x := by
  unfold polar;rw [add_comm];abel

theorem polar_zero (p : q 0=0) (x : K) : polar q 0 x=0 := by
  simp [polar,p]

theorem polar_add (p : Grade 2 q) (z : q 0=0) (x y w : K) :
    polar q (x+y) w=polar q x w + polar q y w := by
  have r := p w y x 0
  simp only [slide,zero_add,z] at r
  unfold polar
  have t : q (x+y+w) - q (x+y) - (q (x+w) - q x) = q (y+w) - q y - (q w - 0) := r
  calc
    _ = q (x+y+w) - q (x+y) - (q (x+w) - q x) + (q (x+w)-q x-q w) := by abel
    _ = _ := by rw [t];abel

theorem polar_unit (p : Grade 2 q) (z : q 0=0) (c : K)
    (v : c=0 ∨ c=1 ∨ c= -1) (x y : K) :
    polar q (c*x) y=polar q x (c*y) := by
  rcases v with rfl|rfl|rfl
  · simp only [zero_mul,polar_zero z,polar_swap q x 0]
  · simp only [one_mul]
  simp only [neg_one_mul]
  have s := polar_add p z (-x) x y
  have t := polar_add p z (-y) y x
  rw [neg_add_cancel,polar_zero z] at s t
  rw [polar_swap q (-y) x,polar_swap q y x] at t
  exact add_right_cancel (s.symm.trans t)

theorem polar_invariant (h : a ≠ 0) (s : ∀ x, q (a*x) = q x) (x y : K) :
    polar q (a*x) y=polar q x (a⁻¹*y) := by
  have v : q (a*x+y)=q (x+a⁻¹*y) := by
    simpa only [mul_add, mul_inv_cancel_left₀ h] using s (x+a⁻¹*y)
  have t : q y=q (a⁻¹*y) := by simpa only [mul_inv_cancel_left₀ h] using s (a⁻¹*y)
  unfold polar
  rw [v,s,t]

theorem polar_iterate (h : a ≠ 0) (s : ∀ x, q (a*x) = q x) (x y : K) (j : ℕ) :
    polar q (a^j*x) y=polar q x ((a⁻¹)^j*y) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' a,mul_assoc,polar_invariant h s,ih,pow_succ a⁻¹,mul_assoc]

end FormalResearch.Discrete.Tight.Packed
