import FormalResearch.Discrete.FanMesaGain

/-!
# One denominator bound for both prices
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

theorem mesa_gain (v : 2 ≤ a) (p : 0 < u) (l : u*(m+1)=1)
    (n : 0 < x) (b : x^d=B) (t : T=mesaBase m u x ^ d)
    (j : H=mesaRise a B T) (q : 0 < D) (k : log D ≤ H/4)
    (r : Z ≤ (B*H)^a) (z : Z ≤ 2^d) (y : Z ≤ T) :
    D*Z ≤ mesaLoss a*T ∧ D*Z ≤ mesaLoss a*2^d := by
  have ap : (2:ℝ) ≤ a := by exact_mod_cast v
  have lp : 0 < mesaLoss a := by
    have h : (0:ℝ)<a := by linarith only [ap]
    unfold mesaLoss;positivity
  have tp : 0 < T := by rw [t];unfold mesaBase;positivity
  have bp : 0 < B := by rw [← b];positivity
  rcases le_or_gt T (B^a) with g|g
  · have u' : log (T/B^a) ≤ 0 :=
      log_nonpos (by positivity) ((div_le_one (by positivity)).mpr g)
    rw [j,mesaRise,max_eq_left u',add_zero] at k
    have f : D ≤ mesaLoss a := by
      apply le_trans (b:=exp 1)
      · rw [← log_le_log_iff q (exp_pos _),log_exp]
        linarith only [k]
      exact le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (by linarith only [ap]))
    exact ⟨(mul_le_mul_of_nonneg_left y q.le).trans (mul_le_mul_of_nonneg_right f tp.le),
      (mul_le_mul_of_nonneg_left z q.le).trans (mul_le_mul_of_nonneg_right f (by positivity))⟩
  have m' : 1 < T/B^a := (one_lt_div (by positivity)).mpr g
  rw [mesaRise,max_eq_right (log_pos m').le] at j
  have w := (mul_le_mul_of_nonneg_left r q.le).trans
    (mesa_log_gain v bp tp q j (by linarith only [j,log_pos m']) k)
  exact ⟨w,w.trans (mul_le_mul_of_nonneg_left (mesa_high_gain v p l n b t g) lp.le)⟩

end FormalResearch.Discrete.Paths.Fan
