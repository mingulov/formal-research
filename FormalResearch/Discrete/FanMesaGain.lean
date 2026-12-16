import FormalResearch.Discrete.FanMesaChoose

/-!
# A large rise forces the balanced value below the binary cap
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

def mesaLoss (a : ℕ) := exp 1 * (2*(a:ℝ))^a

theorem mesa_log_gain (v : 2 ≤ a) (l : 0 < B) (t : 0 < T)
    (p : 0 < D) (h : H = 1+log (T/B^a)) (r : 1 ≤ H)
    (k : log D ≤ H/4) :
    D*(B*H)^a ≤ mesaLoss a*T := by
  have n : (2:ℝ) ≤ a := by exact_mod_cast v
  have q : (0:ℝ) < a := by linarith only [n]
  have i := zero_lt_one.trans_le r
  have o := log_le_sub_one_of_pos (by positivity : 0 < H/(2*a))
  rw [log_div i.ne' (by positivity)] at o
  have j := mul_le_mul_of_nonneg_right o (by positivity : 0 ≤ 2*(a:ℝ))
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at j
  rw [log_div t.ne' (by positivity),log_pow] at h
  unfold mesaLoss
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul p.ne' (by positivity),log_pow,log_mul l.ne' i.ne',
    log_mul (by positivity) t.ne',log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_pow]
  linarith only [h,k,j,n,r]

theorem mesa_high_gain (v : 2 ≤ a) (p : 0 < u) (l : u*(m+1)=1)
    (n : 0 < x) (b : x^d=B) (t : T=mesaBase m u x ^ d)
    (g : B^a < T) : T ≤ 2^d := by
  have q : x < 2 := by
    by_contra! w
    have j : 1 ≤ B := b ▸ one_le_pow₀ (by linarith only [w] : 1 ≤ x)
    have k := pow_le_pow_left₀ (by unfold mesaBase;positivity :
      0 ≤ mesaBase m u x) (mesa_below p l w) d
    rw [← t,b] at k
    exact g.not_ge (k.trans (by simpa using pow_le_pow_right₀ j (show 1 ≤ a by omega)))
  rw [t]
  exact pow_le_pow_left₀ (by unfold mesaBase;positivity) (mesa_above p l q.le) _

end FormalResearch.Discrete.Paths.Fan
