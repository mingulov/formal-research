import FormalResearch.Discrete.PackedGradeFree

/-!
# An elementary incidence bound via varying affine maps
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {x y : K}

omit [Fintype K] in
def orbitMix (h : x ≠ y) : (K × K) ≃ (K × K) where
  toFun w := (w.2+w.1*x,w.2+w.1*y)
  invFun t := ((t.1-t.2)/(x-y),t.1-(t.1-t.2)/(x-y)*x)
  left_inv := by
    intro w
    ext <;> simp only <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv := by
    intro w
    ext <;> simp only <;> field_simp [sub_ne_zero.mpr h] <;> ring

theorem orbit_orthogonal (g : K → ℝ) (z : ∑ t, g t = 0) (h : x ≠ y) :
    ∑ w : K × K, g (w.2+w.1*x) * g (w.2+w.1*y) = 0 := by
  have b : ∑ w : K × K, g w.1 * g w.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,z,mul_zero,sum_const_zero]
  exact ((orbitMix h).sum_comp (fun w => g w.1 * g w.2)).trans b

theorem orbit_diagonal (g : K → ℝ) (x : K) :
    ∑ w : K × K, g (w.2+w.1*x) * g (w.2+w.1*x) =
      (Fintype.card K : ℝ) * ∑ t, (g t)^2 := by
  rw [Fintype.sum_prod_type]
  have p (a : K) : ∑ t : K, g (t+a*x) * g (t+a*x) = ∑ t, (g t)^2 := by
    simp only [sq]
    exact Equiv.sum_comp (Equiv.addRight (a*x)) (fun w => g w * g w)
  simp only [p,sum_const,card_univ,nsmul_eq_mul]

theorem orbit_variance (H : Finset K) (g : K → ℝ) (z : ∑ t, g t = 0) :
    ∑ w : K × K, (∑ x ∈ H, g (w.2+w.1*x))^2 =
      (H.card:ℝ)*((Fintype.card K : ℝ) * ∑ t, (g t)^2) := by
  calc
    _ = ∑ x ∈ H, ∑ y ∈ H, ∑ w : K × K, g (w.2+w.1*x) * g (w.2+w.1*y) := by
      simp only [sq,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _ ∈ H, (Fintype.card K : ℝ) * ∑ t, (g t)^2 := by
      apply sum_congr rfl
      intro x hx
      rw [sum_eq_single_of_mem x hx (fun y _ h => orbit_orthogonal g z (Ne.symm h))]
      exact orbit_diagonal g x
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def orbitWeight (A : Finset K) (x : K) : ℝ :=
  (if x ∈ A then (Fintype.card K:ℝ) else 0) - A.card

omit [Field K] in
theorem orbit_center (A : Finset K) : ∑ t, orbitWeight A t = 0 := by
  simp only [orbitWeight,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Field K] in
theorem orbit_energy (A : Finset K) :
    ∑ t, (orbitWeight A t)^2 =
      (Fintype.card K:ℝ) * A.card * (Fintype.card K - (A.card:ℝ)) := by
  let q : ℝ := Fintype.card K
  let m : ℝ := A.card
  have p (x : K) : (orbitWeight A x)^2 =
      (if x ∈ A then q^2-2*q*m else 0) + m^2 := by
    unfold orbitWeight q m
    split_ifs <;> ring
  simp only [p,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,nsmul_eq_mul]
  unfold q m
  ring

end FormalResearch.Discrete.Tight.Packed
