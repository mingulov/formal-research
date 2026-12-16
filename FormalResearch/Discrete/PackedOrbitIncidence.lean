import FormalResearch.Discrete.PackedOrbitVariance

/-!
# A dimension obstruction when additive differences miss a product set
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

theorem orbit_incidence (H A : Finset K) (h : H.Nonempty) (a : A.Nonempty)
    (p : ∀ x ∈ H, ∀ y ∈ H, ∀ t ∈ A, t+x*y ∉ A) :
    (H.card:ℝ)^2*(A.card:ℝ)^2 ≤
      (Fintype.card K:ℝ)^2 * ((Fintype.card K:ℝ) - A.card) := by
  let G (w : K × K) := (∑ y ∈ H, orbitWeight A (w.2+w.1*y))^2
  have m : ∑ w ∈ H ×ˢ A, G w ≤ ∑ w, G w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have l : ∑ w ∈ H ×ˢ A, G w =
      ((H.card:ℝ)*A.card)*((H.card:ℝ)*(-(A.card:ℝ)))^2 := by
    have e : ∀ w ∈ H ×ˢ A, G w = ((H.card:ℝ)*(-(A.card:ℝ)))^2 := by
      rintro ⟨x,t⟩ hw
      obtain ⟨hx,ht⟩ := mem_product.mp hw
      unfold G
      congr 1
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro y hy
      simp only [orbitWeight,if_neg (p _ hx _ hy _ ht),zero_sub]
    rw [sum_congr rfl e,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  rw [l] at m
  unfold G at m
  rw [orbit_variance H _ (orbit_center A),orbit_energy] at m
  have u : 0 < H.card := card_pos.mpr h
  have v : 0 < A.card := card_pos.mpr a
  apply le_of_mul_le_mul_left _ (show 0 < (H.card:ℝ)*A.card by positivity)
  linarith only [m]

theorem orbit_root_bound {q m h b : ℝ}
    (a : 1 < q) (c : 0 < m) (v : m ≤ 1 ∨ 2 ≤ m) (f : 1 ≤ b) (u : q-1 ≤ b*h)
    (j : h^2*m^2 ≤ q^2*(q-m)) :
    m^2 < b^2*q := by
  by_cases e : m ≤ 1
  · have z : 1 ≤ b^2 := one_le_pow₀ f
    exact lt_of_le_of_lt (pow_le_one₀ c.le e) (a.trans_le (le_mul_of_one_le_left (by linarith) z))
  have e' : 2 ≤ m := v.resolve_left e
  by_contra! r
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ q-1) u 2)
    (sq_nonneg m)
  have y := mul_le_mul_of_nonneg_left r (sq_nonneg (q-1))
  have d := mul_le_mul_of_nonneg_left j (sq_nonneg b)
  have pos : 0 < b^2*q := by
    have u : 0 < b := by linarith
    have v : 0 < q := by linarith
    positivity
  have p := mul_nonneg (sq_nonneg (b*q)) (by linarith : 0 ≤ m-2)
  linarith only [z,y,d,p,pos]

end FormalResearch.Discrete.Tight.Packed
