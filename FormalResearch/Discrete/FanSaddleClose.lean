import FormalResearch.Discrete.FanSaddleForce

/-!
# Nearby prices force the saturated obstruction
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_close (v : 2 ≤ a) (e : ε=saddleE a)
    (h : u=(1/2)^a) (l : 1 ≤ L)
    (w : u/4 ≤ P) (q : P ≤ Q)
    (x : (Q/P)^d=L) (c : Q ≤ P+ε) :
    L^a ≤ (u/(u*(1-u/8)))^d := by
  obtain ⟨n,_,j,k⟩ := saddle_small v e h
  have up : 0 < u := by rw [h];positivity
  have p : 0 < P := by linarith only [up,w]
  have qp := p.trans_le q
  have z : 0 < 1-u/8 := by linarith only [k]
  have t : (a:ℝ)*log (Q/P) ≤ u/8 := by
    have b := log_le_sub_one_of_pos (div_pos qp p)
    have g := mul_le_mul_of_nonneg_right b p.le
    rw [sub_mul,div_mul_cancel₀ _ p.ne'] at g
    apply le_of_mul_le_mul_right _ p
    linarith only [j,mul_le_mul_of_nonneg_left (by linarith only [g,c] :
      log (Q/P)*P ≤ ε) (Nat.cast_nonneg (α:=ℝ) a),mul_le_mul_of_nonneg_left w up.le]
  have m : u/8 ≤ log (u/(u*(1-u/8))) := by
    rw [show u/(u*(1-u/8))=(1-u/8)⁻¹ by field_simp,log_inv]
    linarith only [log_le_sub_one_of_pos z]
  have lp := zero_lt_one.trans_le l
  apply (log_le_log_iff (pow_pos lp a) (by positivity)).mp
  rw [log_pow,log_pow,← x,log_pow]
  linarith only [mul_le_mul_of_nonneg_left (t.trans m) (Nat.cast_nonneg (α:=ℝ) d)]

theorem saddle_separate (v : 2 ≤ a) (e : ε=saddleE a)
    (f : saddleFit m a b d C) (j : D=saddleA a m*C)
    (h : u=(1/2)^a) (m' : m+1=2^a) (t : L=gaugeIndex b) (l : 1 ≤ L)
    (w : u/4 ≤ P) (q : P ≤ Q) (x : (Q/P)^d=L) (n : D ≤ L^a) :
    P+ε ≤ Q := by
  by_contra! c
  obtain ⟨p,k,_,a'⟩ := saddle_small v e h
  have up : 0 < u := by rw [h];positivity
  have i : 0 < u*(1-u/4) := mul_pos up (by linarith only [a'])
  have y : u*(1-u/4) < u*(1-u/8) :=
    mul_lt_mul_of_pos_left (by linarith only [up]) up
  have z : u*(1-u/8) ≤ u := mul_le_of_le_one_right up.le (by linarith only [up])
  have g := n.trans (saddle_close v e h l w q x c.le)
  have b' := saddle_force v e f j h t l i y z n
    (g.trans (pow_le_pow_left₀ (div_pos up (i.trans y)).le
      (div_le_div_of_nonneg_left up.le i y.le) d))
    (g.trans (le_mul_of_one_le_left (pow_pos (div_pos up (i.trans y)) d).le l))
  have o : u*(m+1)=1 := by rw [h];exact cusp_power _ m'
  linarith only [b',k,up,o,congrArg (fun x => u*x) o,mul_le_mul_of_nonneg_left a' up.le]

end FormalResearch.Discrete.Paths.Fan
