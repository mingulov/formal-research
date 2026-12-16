import FormalResearch.Discrete.PackedTracePolar

/-!
# Frobenius obstruction for arbitrary quadratic side checks
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {q : K → Trice} {a : K} {k b : ℕ}

theorem polar_terms (p : Grade 2 q) (z : q 0=0) (x y : K) (f g : ℕ → K)
    (e : ∀ i, polar q (f i) y = polar q x (g i)) (S : Finset ℕ) :
    polar q (∑ i ∈ S, f i) y=polar q x (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,polar_zero z,polar_swap q x 0]
  | @insert i S d ih =>
    rw [sum_insert d,sum_insert d,polar_add p z,e,ih,polar_swap q x (g i + _),
      polar_add p z,polar_swap q (g i) x,polar_swap q (∑ j ∈ S, g j) x]

variable [CharP K 3]

theorem polar_sweep (p : Grade 2 q) (z : q 0=0) (h : a ≠ 0)
    (s : ∀ x, q (a*x) = q x) (v : a^(3^k)=a) (x y : K) :
    polar q ((sweep a k).eval a*x) y=polar q x ((sweep a k).eval a⁻¹*y) := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,
    Finset.sum_mul,Finset.sum_mul]
  apply polar_terms p z
  intro i
  rw [mul_comm ((sweep a k).coeff i) (a^i),mul_assoc,
    polar_iterate h s,polar_unit p z _ (sweep_scalars v i)]
  ring_nf

theorem polar_void {u : Kˣ} (p : Grade 2 q) (z : q 0=0)
    (s : ∀ x, q ((u:K)*x) = q x) (v : (u:K)^(3^k)=(u:K))
    (a : orderOf u=b) (n : 0<k) (r : ∀ j : ℕ, ¬b ∣ 3^j+1) (x y : K) :
    polar q x y=0 := by
  let c := (sweep (u:K) k).eval (u:K)⁻¹
  have t : c≠0 := sweep_inverse a r k
  have o := polar_sweep p z (Units.ne_zero u) s v x (c⁻¹*y)
  rw [sweep_root n,zero_mul,polar_zero z, show (sweep (u:K) k).eval (u:K)⁻¹=c by rfl,
    mul_inv_cancel_left₀ t] at o
  exact o.symm

theorem polar_vanish {u : Kˣ} (p : Grade 2 q) (z : q 0=0)
    (s : ∀ x, q ((u:K)*x)=q x) (v : (u:K)^(3^k)=(u:K))
    (a : orderOf u=b) (n : 0<k) (r : ∀ j : ℕ, ¬b ∣ 3^j+1) (x : K) :
    q x=0 := by
  have e : (u:K)-1 ≠ 0 := by
    intro w
    have ua : u=1 := Units.ext (sub_eq_zero.mp w)
    rw [ua,orderOf_one] at a
    exact r 0 (by rw [← a]; exact one_dvd _)
  let y := ((u:K)-1)⁻¹*x
  have d : x+y=(u:K)*y := by
    have w : ((u:K)-1)*y = x := mul_inv_cancel_left₀ e x
    rw [sub_mul,one_mul] at w
    exact (sub_eq_iff_eq_add.mp w).symm
  have o := polar_void p z s v a n r x y
  rw [polar,d,s] at o
  exact (sub_eq_self.mp (sub_eq_zero.mp o))

end FormalResearch.Discrete.Tight.Packed
