import FormalResearch.Discrete.FanPermitHub

/-!
# A discrete half-alphabet threshold at twice the width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law Bool} {s x w z y t : ℝ}

def permitTax (a : ℕ) := (2*(a:ℝ)-1)/4
def permitCost (a : ℕ) (P : ℝ) :=
  (2*P)^a * ((P/(1-1/(a:ℝ)))^(a-1)*permitTax a)

theorem permit_tax_paid (ha : 2 ≤ a) (h : permitTuned a q P)
    (b : P^a ≤ t * (q.p true * s)) : permitTax a ≤ t * ((a:ℝ)*s) := by
  have n : (0:ℝ) < a := by positivity
  have g : (a:ℝ)*P^a = q.p true * permitTax a := by
    rw [h.2.2,h.2.1,permitTax]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (permit_tuned_interval ha h).2.1
  rw [← g]
  exact (mul_le_mul_of_nonneg_left b n.le).trans_eq (by ring)

/-- Below a letters there is a whole missing atom, not just a strict inequality. -/
theorem permit_quadratic (ha : 2 ≤ a) (nt : 1 ≤ y)
    (eq : s = (k:ℝ)/(2*a)) (b : permitTax a ≤ y * ((a:ℝ)*s)) :
    2*(1-s) ≤ y^2 := by
  have n : (0:ℝ) < a := by positivity
  have g : 2*(a:ℝ)*s = k := by rw [eq,mul_div_cancel₀ _ (by positivity)]
  by_cases low : a ≤ k
  · have u : 1/2 ≤ s := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*a by positivity)
      linarith only [g,show (a:ℝ) ≤ k by exact_mod_cast low]
    nlinarith only [u,nt]
  have w : (k:ℝ)+1 ≤ a := by exact_mod_cast (show k+1 ≤ a by omega)
  have u : 1+2*s ≤ 4*y*s := by
    apply le_of_mul_le_mul_left _ n
    unfold permitTax at b
    linarith only [g,w,b]
  have p : 0 < s := by
    have r : 0 ≤ s := by rw [eq]; positivity
    exact lt_of_le_of_ne r fun e => by rw [← e] at u; norm_num at u
  have d : 3-2*s ≤ 2*y := by
    apply le_of_mul_le_mul_left _ p
    nlinarith only [u,sq_nonneg (1-2*s)]
  nlinarith only [d,sq_nonneg (y-1)]

theorem permit_hub_charge (ha : 2 ≤ a) (h : permitTuned a q P) (l : s < 1)
    (nw : 1 ≤ w) (nt : 1 ≤ t) (u : P ≤ w * (1-s)) (v : P^a ≤ t * (q.p true * s)) :
    (P/(1-1/(a:ℝ)))^(a-1)*permitTax a ≤ w^(a-1)*t := by
  obtain ⟨p,_,_,n,_⟩ := permit_tuned_interval ha h
  have g := permit_tax_paid ha h v
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos n _)]
  refine le_trans (mul_le_mul_of_nonneg_left g (pow_nonneg p.le _)) ?_
  have q := pow_le_pow_left₀ p.le u (a-1)
  rw [mul_pow] at q
  have r : 0 ≤ (a:ℝ)*s := by
    have k : (2:ℝ) ≤ a := by exact_mod_cast ha
    exact nonneg_of_mul_nonneg_right (le_trans (by unfold permitTax; linarith) g) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_right q (mul_nonneg (zero_le_one.trans nt) r)) ?_
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left
    (permit_hub_tangent ha l) (mul_nonneg (pow_nonneg (zero_le_one.trans nw) _) (zero_le_one.trans nt)))

end FormalResearch.Discrete.Paths.Fan
