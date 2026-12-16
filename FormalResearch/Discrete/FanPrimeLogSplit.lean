import FormalResearch.Discrete.FanPrimeValuation

/-!
# Counting the prime contributions to the logarithm

All plus terms on the odd divisor interval divide the
last one, so only a single finite prime set is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

theorem log_factor_sum (n : ℕ) (u : n ≠ 0) {T : Finset ℕ}
    (l : n.primeFactors ⊆ T) :
    log n = ∑ p ∈ T, (n.factorization p:ℝ) * log p := by
  have v := Nat.prod_factorization_pow_eq_self u
  rw [Nat.prod_factorization_eq_prod_primeFactors] at v
  have h : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by exact_mod_cast v.symm
  rw [h,Real.log_prod]
  · rw [← sum_subset l (f:=fun p => (n.factorization p:ℝ)*log p) ?_]
    · simp [Real.log_pow]
    intro p _ t
    have e : n.factorization p = 0 := by
      by_cases r : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun d => t (Nat.mem_primeFactors.mpr ⟨r,d,u⟩))
      exact Nat.factorization_eq_zero_of_not_prime n r
    simp [e]
  intro p t
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors t).ne_zero)

theorem plus_divides (g : Odd m) (t : j ∣ m) (c : ℕ) : plusTerm (c*j) ∣ plusTerm (c*m) := by
  obtain ⟨a,rfl⟩ := t
  have h := g.of_dvd_nat (dvd_mul_left _ _)
  unfold plusTerm
  rw [← mul_assoc,pow_mul 3 _ a,pow_mul 2 _ a]
  exact h.nat_add_dvd_pow_add_pow _ _

theorem mob_decompose (z : 0 < c) (g : Odd m) :
    mobLog c m = ∑ p ∈ (plusTerm (c*m)).primeFactors, plusLayer p c m * log p := by
  let T := (plusTerm (c*m)).primeFactors
  have l (d) (u : d ∈ m.divisors) : (plusTerm (c*d)).primeFactors ⊆ T :=
    Nat.primeFactors_mono (plus_divides g (Nat.mem_divisors.mp u).1 c) (plus_pos _).ne'
  unfold mobLog
  rw [sum_congr rfl (fun d u => congrArg (fun x => (μ (m/d):ℝ)*x)
    (log_factor_sum _ (plus_pos _).ne' (l d u)))]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p t
  obtain ⟨v,q,_⟩ := Nat.mem_primeFactors.mp t
  have a := plus_large v (Nat.mul_pos z g.pos) q
  rw [← layer_mobius v a g,sum_mul]
  simp only [mul_assoc]
end FormalResearch.Discrete.Paths.Fan
