import FormalResearch.Discrete.FanRimPay

/-!
# One scale for the dense-copy regime
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

def rimK (M : ℕ) := (M:ℝ)*(M-1:ℕ)
def rimA (M : ℕ) := 128*(M:ℝ)^3
def rimD (M : ℕ) := 64*(M:ℝ)*rimK M
def rimConstant (a M : ℕ) :=
  max (gaugeConstant M) (rimBudget a (rimA M) (rimA M*rimD M))

theorem rim_k (m : 2 ≤ M) : 1 ≤ rimK M := by
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ M by omega))
    (by exact_mod_cast (show 1 ≤ M-1 by omega))

theorem rim_scales (m : 2 ≤ M) (e : (M:ℝ)*u=1)
    (c : 1 ≤ C) (s' : s ≤ 4*rimK M) (q : C ≤ b)
    (w : (b:ℝ)*u ≤ 4*C*s*(1+log C)) :
    ∃ α τ : ℝ, 0 < α ∧ 128*(M*α)=u^2 ∧ 0 < τ ∧ τ ≤ 1/32 ∧
      1 ≤ rimA M ∧ 1 ≤ rimA M*rimD M ∧ 1/2 ≤ rimA M*α ∧
      (1/2)^b ≤ (rimA M*rimD M)*(α*τ) ∧
      1/2 ≤ rimA M*rimD M*C*(α*τ) ∧ 4*b*τ ≤ 1+log C := by
  have j : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have p := zero_lt_one.trans_le j
  have k := rim_k m
  have a : 1 ≤ rimA M := by
    unfold rimA
    linarith only [one_le_pow₀ (n:=3) j]
  have d : 32 ≤ rimD M := by
    unfold rimD
    linarith only [one_le_mul_of_one_le_of_one_le j k]
  have dp : 0 < rimD M := by linarith only [d]
  have ap := zero_lt_one.trans_le a
  have cp := zero_lt_one.trans_le c
  refine ⟨1/rimA M,1/(rimD M*C),by positivity,?_,by positivity,?_,a,
    one_le_mul_of_one_le_of_one_le a (by linarith only [d]),?_,?_,?_,?_⟩
  · rw [show u=1/(M:ℝ) from (eq_div_iff p.ne').mpr (by rw [mul_comm,e])]
    unfold rimA
    field_simp
  · exact one_div_le_one_div_of_le (by norm_num)
      (d.trans (le_mul_of_one_le_right dp.le c))
  · rw [← mul_div_assoc,mul_one,div_self ap.ne']
    norm_num
  · have z := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ (1/2:ℝ)^b)
    field_simp
    linarith only [z,gauge_half b]
  · field_simp
    norm_num
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have j' := mul_le_mul_of_nonneg_left w p.le
  have l := mul_le_mul_of_nonneg_right s' (by have := log_nonneg c;positivity : (0:ℝ) ≤ M*C*(1+log C))
  unfold rimD
  linarith only [j',l,congrArg (fun t => (b:ℝ)*t) e]

end FormalResearch.Discrete.Paths.Fan
