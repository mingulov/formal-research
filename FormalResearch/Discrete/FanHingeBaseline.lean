import FormalResearch.Discrete.FanHingeFloor

/-!
# The baseline cannot obstruct the second transition
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

def hingeTheta (a : ℕ) (y : ℝ) := log y/(2*a+1)
def hingeBill (a : ℕ) (y : ℝ) :=
  exp ((2*a:ℝ)/(4*hingeTheta a y) - log (hingeTheta a y))

theorem hinge_base_log (v : 2 ≤ a) (k : 1 ≤ d) (p : 1 < y)
    (n : 0 < B) (g : q=d*log y-log B) (l : q^2 ≤ d) (e : L=B*d)
    (i : 0 < Z) (t : -((a:ℝ)*|q|) ≤ log Z) :
    L ≤ hingeBill a y*(B^a*Z) := by
  let c := hingeTheta a y
  have yp := log_pos p
  have m : (0:ℝ) < d := by exact_mod_cast k
  have h : 0 < c := div_pos yp (by positivity)
  have x : c*(2*a+1)=log y := div_mul_cancel₀ _ (by positivity)
  have j := hinge_square l h
  have f := log_le_sub_one_of_pos (mul_pos h m)
  rw [log_mul h.ne' m.ne'] at f
  have a' : (2:ℝ) ≤ a := by exact_mod_cast v
  have g0 : (d:ℝ)*log y ≤ (a-1:ℝ)*(d*log y) :=
    le_mul_of_one_le_left (by positivity) (by linarith only [a'])
  have b0 : log L ≤ (2*a:ℝ)/(4*c) - log c + log (B^a*Z) := by
    rw [e,log_mul n.ne' m.ne',log_mul (by positivity) i.ne',log_pow,
      show (2*a:ℝ)/(4*c)=(2*a:ℝ)*(1/(4*c)) by ring]
    linarith only [g0,congrArg (fun z => z*(d:ℝ)) x,f,t,abs_nonneg q,
      mul_le_mul_of_nonneg_left (le_abs_self q) (by linarith only [a'] : 0 ≤ (a-1:ℝ)),
      congrArg (fun z => (a-1:ℝ)*z) g,
      mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (2*a:ℝ))]
  apply (log_le_log_iff (by rw [e];positivity) (by unfold hingeBill;positivity)).mp
  rw [hingeBill,log_mul (exp_pos _).ne' (by positivity),log_exp]
  exact b0

end FormalResearch.Discrete.Paths.Fan
