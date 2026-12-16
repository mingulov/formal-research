import FormalResearch.Discrete.FanMesaBase

/-!
# Balancing at a single reference root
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

theorem mesa_excess (_u' : 0 < u) (m' : u*(m+1)=1)
    (p : 0 < P) (q : P < Q) (l : Q ≤ u)
    (g' : g=2*P+m*Q-1) (b : 0 < g) :
    g ≤ u ∧ u/P ≤ 2 := by
  have t := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) m)
  refine ⟨by linarith only [t,m',g',q,l],(div_le_iff₀ p).mpr ?_⟩
  linarith only [t,m',g',b]

theorem mesa_price (u' : 0 < u) (p : 0 < P) (q : 0 < Q)
    (g' : g=2*P+m*Q-1) (b : 0 < g) (_k : 0 < B)
    (e : x^d=B) (n : 0 < x) (j : T=mesaBase m u x ^ d)
    (a : 0 ≤ s) (w : z=B*s)
    (l : C ≤ (u/P)^d) (t : C ≤ z*(u/Q)^d) :
    C*(1+g)^d ≤ (1+s)*T := by
  have h : 0 < T := by rw [j];unfold mesaBase;positivity
  rcases le_total Q (x*P) with y|y
  · have i : u/P*(1+g) ≤ mesaBase m u x := by
      unfold mesaBase
      rw [div_mul_eq_mul_div,div_le_iff₀ p]
      have b := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ u*m)
      linarith only [b,congrArg (fun t => u*t) g']
    refine (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (1+g)^d)).trans
      (le_trans ?_ (le_mul_of_one_le_left h.le (le_add_of_nonneg_right a)))
    rw [j,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) i _
  have i : x*(u/Q)*(1+g) ≤ mesaBase m u x := by
    unfold mesaBase
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_left y u'.le,congrArg (fun t => (x*u)*t) g']
  have v := pow_le_pow_left₀ (by positivity : 0 ≤ x*(u/Q)*(1+g)) i d
  rw [mul_pow,mul_pow,e,← j] at v
  have f := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (1+g)^d)
  rw [w] at f
  linarith only [f,mul_le_mul_of_nonneg_left v a,h]

end FormalResearch.Discrete.Paths.Fan
