import FormalResearch.Discrete.PackedTraceLinear

/-!
# The polynomial separating a root of unity from its inverse
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial
variable {K : Type} [Field K] {a : K} {k b : ℕ}

def sweep (a : K) (k : ℕ) : K[X] :=
  ∏ i ∈ range k, (X-C (a^(3^i)))

theorem sweep_root (p : 0<k) (a : K) : (sweep a k).eval a = 0 := by
  rw [sweep,eval_prod]
  exact prod_eq_zero (mem_range.mpr p) (by simp)

theorem sweep_inverse {u : Kˣ} (v : orderOf u=b) (z : ∀ j : ℕ, ¬b ∣ 3^j+1)
    (k : ℕ) : (sweep (u:K) k).eval (u:K)⁻¹ ≠ 0 := by
  rw [sweep,eval_prod]
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro r
  apply z j
  rw [← v,orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one,pow_succ _ (3^j),← r,
    inv_mul_cancel₀ (Units.ne_zero u)]

variable [CharP K 3]

theorem sweep_stable (v : a^(3^k)=a) :
    Polynomial.map (frobenius K 3) (sweep a k) = sweep a k := by
  let g := fun i : ℕ => X-C (a^(3^i))
  have e : ∏ i ∈ range k, g (i+1) = ∏ i ∈ range k, g i := by
    have w := prod_range_succ' g k
    rw [prod_range_succ,show g k=g 0 by simp only [g,v,pow_zero,pow_one]] at w
    exact mul_right_cancel₀ (show g 0≠0 from X_sub_C_ne_zero _) w.symm
  rw [sweep,Polynomial.map_prod,← e]
  apply prod_congr rfl
  intro i _
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,frobenius_def,
    g,pow_succ 3 i,pow_mul]

theorem sweep_scalars (v : a^(3^k)=a) (i : ℕ) :
    (sweep a k).coeff i=0 ∨ (sweep a k).coeff i=1 ∨ (sweep a k).coeff i= -1 := by
  let c := (sweep a k).coeff i
  have p : c^3=c := by
    change (frobenius K 3) ((sweep a k).coeff i) = _
    rw [← coeff_map,sweep_stable v]
  have d : c*(c-1)*(c+1)=0 := by
    calc
      _ = c^3-c := by ring
      _ = 0 := sub_eq_zero.mpr p
  rcases mul_eq_zero.mp d with h|h
  · rcases mul_eq_zero.mp h with t|t
    · exact Or.inl t
    · exact Or.inr (Or.inl (sub_eq_zero.mp t))
  exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

end FormalResearch.Discrete.Tight.Packed
