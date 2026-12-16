import FormalResearch.Discrete.FanRidgeInput

/-!
# A uniform correlated-law penalty from the four-event cover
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
variable {u t τ σ ρ ε s x : ℝ}

def ridgeFloor (u P Q L : ℝ) (a d : ℕ) :=
  min (L^a) (min ((u/P)^d) (L*(u/Q)^d))
def ridgeLoss (m a : ℕ) (D : ℝ) := (m+1:ℝ)+1+m*D+m*D^a

theorem ridge_floor (up : 0 < u) (pp : 0 < P) (qp : 0 < Q)
    (lp : 0 < L) (z : 0 < x) (cp : 0 ≤ C) (h : 2*x*L=D)
    (g : s*L^a ≤ 1) (n : 0 ≤ s)
    (l : 1 ≤ C*((m+1)*s+(P/u)^d+m*((2*x)*(Q/u)^d)+m*(2*x)^a)) :
    ridgeFloor u P Q L a d ≤ ridgeLoss m a D*C := by
  let F := ridgeFloor u P Q L a d
  have v : F ≤ L^a := min_le_left _ _
  have w : F ≤ (u/P)^d := (min_le_right _ _).trans (min_le_left _ _)
  have t : F ≤ L*(u/Q)^d := (min_le_right _ _).trans (min_le_right _ _)
  have e : (P/u)^d*F ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_
    rw [← mul_pow,div_mul_div_cancel₀ up.ne',div_self pp.ne',one_pow]
  have k : 2*x*(Q/u)^d*F ≤ D := by
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← mul_pow,div_mul_div_cancel₀ up.ne',div_self qp.ne',one_pow,
      mul_one,h]
  have b : (2*x)^a*F ≤ D^a :=
    (mul_le_mul_of_nonneg_left v (by positivity)).trans_eq (by rw [← mul_pow,h])
  have a' := (mul_le_mul_of_nonneg_left v n).trans g
  have j : ((m+1)*s+(P/u)^d+m*((2*x)*(Q/u)^d)+m*(2*x)^a)*F ≤ ridgeLoss m a D := by
    unfold ridgeLoss
    linarith only [mul_le_mul_of_nonneg_left a' (by positivity : (0:ℝ) ≤ m+1),
      e,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) m)]
  have o : 0 ≤ F := by unfold F ridgeFloor;positivity
  change F ≤ _
  linarith only [mul_le_mul_of_nonneg_left j cp,mul_le_mul_of_nonneg_right l o]

end FormalResearch.Discrete.Paths.Fan
