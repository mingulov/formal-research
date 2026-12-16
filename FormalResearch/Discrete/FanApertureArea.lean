import FormalResearch.Discrete.FanApertureDense

/-!
# Charging repeated labels to the shared earlier projection
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m r : ℕ} [NeZero m] {f : FiniteTable m}
variable {G Y : FiniteLetter m → Prop} {q v : Law (Fin 3)}

omit [NeZero m] in
theorem aperture_area (thin : apertureThin r f)
    (cross : ∀ x y, G x → Y y → finiteRel f (sides x y)) :
    (apertureRows G).card * (apertureCols Y).card < r*m := by
  apply thin
  intro x hx y hy
  obtain ⟨_,s,g⟩ := mem_filter.mp hx
  have z := cross (s,x) (0,y) g (mem_filter.mp hy).2
  exact (show s ≠ 1 ∧ f (x,y) = true from z).2

theorem aperture_charge (thin : apertureThin r f)
    (cross : ∀ x y, G x → Y y → finiteRel f (sides x y))
    (b : ∀ y, 0 < (finiteSplit m v).p y → Y y → y.1 = 0)
    (hp : 0 < P) (c : 1 ≤ C) (first : P ≤ C*(finiteSplit m q).mass G)
    (last : P^a ≤ C*(finiteSplit m v).mass Y) :
    (m:ℝ) * P^a ≤ C^2 * v.p 0 * r / P := by
  have n : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have nc := zero_le_one.trans c
  have g := first.trans (mul_le_mul_of_nonneg_left (aperture_rows q G) nc)
  have y := last.trans (mul_le_mul_of_nonneg_left (aperture_cols b) nc)
  have area : ((apertureRows G).card:ℝ)*(apertureCols Y).card ≤ r*(m:ℝ) := by
    exact_mod_cast (aperture_area thin cross).le
  rw [← mul_div_assoc,le_div_iff₀ n] at g
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ n] at y
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ n
  have t := mul_le_mul g y (by positivity) (by positivity)
  have z := mul_le_mul_of_nonneg_left area (show 0 ≤ C^2*v.p 0 from mul_nonneg (sq_nonneg _) (v.nn _))
  linarith only [t,z]

theorem aperture_power {x z Q : ℝ} (na : 1 ≤ a) (hp : 0 < P)
    (n : 0 ≤ Q) (nx : 1 ≤ x)
    (u : P ≤ x*Q) (s : P ≤ z*Q) (b : x^(a-1)*z ≤ C) :
    P^a ≤ C*Q^a := by
  have m := mul_le_mul (pow_le_pow_left₀ hp.le u (a-1)) s hp.le
    (pow_nonneg (mul_nonneg (zero_le_one.trans nx) n) _)
  rw [← pow_succ,Nat.sub_add_cancel na,mul_pow x Q,mul_mul_mul_comm,
    ← pow_succ,Nat.sub_add_cancel na] at m
  exact m.trans (mul_le_mul_of_nonneg_right b (pow_nonneg n _))

end FormalResearch.Discrete.Paths.Fan
