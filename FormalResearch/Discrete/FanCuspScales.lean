import FormalResearch.Discrete.FanCuspLevel

/-!
# Choosing both cutoffs and paying for the hub
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

def cuspK (m : ℕ) := 16*(m:ℝ)^2
def cuspD (m : ℕ) := 100*((m+2:ℕ):ℝ)*cuspK m*((m:ℝ)+1)^2
def cuspConstant (a m : ℕ) := cuspD m^a * exp a * (3*cuspD m*cuspK m)

theorem cusp_scales (p : 3 ≤ m) (l : 1 ≤ L) (c : L ≤ b) (e : u*(m+1)=1)
    (h : (b:ℝ) ≤ 4*(m:ℝ)^2*L*a*(1+log L)) :
    ∃ τ η : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧ 0 < η ∧ 100*(((m+2:ℕ):ℝ)*η)=u^2*τ ∧
      1 ≤ cuspD m ∧ 1 ≤ 3*cuspD m*cuspK m ∧
      1/2 ≤ cuspD m*(1/(4*((m+2:ℕ):ℝ))) ∧ 1/2 ≤ (cuspD m*L)*η ∧
      (1/2)^b ≤ (3*cuspD m*cuspK m)*(η*τ) ∧
      4*b*τ ≤ a*(1+log L) := by
  have mp : (3:ℝ) ≤ m := by exact_mod_cast p
  have k : 4 ≤ cuspK m := by unfold cuspK;nlinarith only [mp]
  have kp : 0 < cuspK m := by linarith only [k]
  have lp := zero_lt_one.trans_le l
  have g : (1:ℝ) ≤ ((m+2:ℕ):ℝ) := by push_cast;linarith only [mp]
  have i : 1 ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by linarith only [mp])
  have d : 4*((m+2:ℕ):ℝ) ≤ cuspD m := by
    unfold cuspD
    have z := one_le_mul_of_one_le_of_one_le (by linarith only [k] : 1 ≤ cuspK m) i
    linarith only [g,mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ (m+2:ℕ))]
  have j : 1 ≤ cuspD m := by linarith only [d,g]
  have dp := zero_lt_one.trans_le j
  refine ⟨1/(cuspK m*L),1/(cuspD m*L),by positivity,?_,by positivity,?_,j,?_,?_,?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (k.trans (le_mul_of_one_le_right kp.le l))
  · rw [show u=1/((m:ℝ)+1) from (eq_div_iff (by positivity)).mpr e]
    unfold cuspD
    field_simp
  · linarith only [k,mul_le_mul_of_nonneg_right j kp.le]
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [d,g]
  · rw [← mul_div_assoc,mul_one,div_self (by positivity)]
    norm_num
  · have t : L^2*(1/2)^b ≤ 3 := le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ lp.le c 2) (by positivity)) (cusp_quadratic b)
    field_simp
    linarith only [t]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  unfold cuspK
  linarith only [h]

end FormalResearch.Discrete.Paths.Fan
