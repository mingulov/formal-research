import FormalResearch.Discrete.FanTollPivot

/-!
# The strict integral margin costs another linear term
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

variable {x r y t : ℕ}

/-- The quadratic alone gives m≥4r²−1. Integrality of the strict
row-degree cap s pushes the first possible order even further. -/
theorem toll_round (p : 1 ≤ r) (q : 1 ≤ x)
    (u : y*(r+1) < 2*m)
    (w : 2*m*(x^2+m) ≤ y*((x^2+m)+x*(m+1))) :
    8*r^2+r ≤ 2*m+6 := by
  have f := Nat.mul_le_mul_left (r+1) w
  have b := Nat.mul_lt_mul_of_pos_right u
    (show 0 < (x^2+m)+x*(m+1) by have : 0 < x := q;positivity)
  have o : r*(x^2+m)<x*(m+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*m))
    linarith only [f,b]
  obtain ⟨j,d⟩ := toll_pivot p o
  have c : 4*r^2*x ≤ r*(x^2+m)+x := by
    have s : 4*r*x ≤ x^2+4*r^2 := by
      have g : (0:ℤ) ≤ (x-2*(r:ℤ))^2 := sq_nonneg _
      zify
      nlinarith only [g]
    linarith only [Nat.mul_le_mul_left r s,Nat.mul_le_mul_left r d,j]
  let z := 4*r^2-1
  have z' : z+1=4*r^2 := by
    unfold z
    have : 1 ≤ r^2 := by nlinarith only [p]
    omega
  have l : z*x ≤ r*(x^2+m) := by
    linarith only [c,congrArg (fun v => v*x) z']
  have k : 2*m*z ≤ y*(z+r*(m+1)) := by
    have t : y ≤ 2*m := by nlinarith only [u]
    have g := cut_factor _ _ _ _ t l
    apply le_of_mul_le_mul_right _ (show 0 < x from q)
    linarith only [g,Nat.mul_le_mul_left r w]
  by_contra! fail
  have yb : y+8 ≤ 8*r := by
    by_contra! he
    have g : 8*r ≤ y+7 := by omega
    linarith only [Nat.mul_le_mul_right (r+1) g,u,fail]
  have t : 8*r*(z+r*(m+1)) < 2*m*z+8*(z+r*(m+1)) := by
    have s : 1 ≤ r^2 := by nlinarith only [p]
    have a := cut_factor _ _ _ _ d (show 2 ≤ 8*r by omega)
    linarith only [a,s,p,z',congrArg (fun v => r*v) z',congrArg (fun v => m*v) z']
  linarith only [k,t,Nat.mul_le_mul_right (z+r*(m+1)) yb]

end FormalResearch.Discrete.Paths.Fan
