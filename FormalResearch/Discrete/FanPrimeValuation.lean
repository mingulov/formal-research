import FormalResearch.Discrete.FanPrimeTower

/-!
# Lifting and inverting on the odd part

The Möbius coefficient of the logarithm has one prime
contribution at the first odd rank and one at each jump.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

theorem layer_tally (hp : p.Prime) (u : 5 ≤ p) (z : 0 < n) (g : Odd n) :
    ∑ j ∈ n.divisors, plusLayer p c j = ((plusTerm (c*n)).factorization p:ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases e : plusRank p c ∣ n
  · obtain ⟨a,rfl⟩ := e
    have hu : Odd a := g.of_dvd_nat (dvd_mul_left _ _)
    have ht := g.of_dvd_nat (dvd_mul_right _ _)
    have h : p ∣ plusTerm (c*plusRank p c) := (rank_iff hp u ht).mp (dvd_refl _)
    have nd : ¬p ∣ 3^(c*plusRank p c) := by
      intro b
      have q := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow b)
      omega
    rw [jump_tally hp u hu.pos]
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    unfold plusTerm
    rw [← mul_assoc,pow_mul 3 _ a,pow_mul 2 _ a,padicValNat.pow_add_pow (hp.odd_of_ne_two (by omega)) h nd hu]
    simp
  have f := mt (rank_iff (c:=c) hp u g).mpr e
  rw [Nat.factorization_eq_zero_of_not_dvd f,Nat.cast_zero]
  apply sum_eq_zero
  intro i hi
  have t := (Nat.mem_divisors.mp hi).1
  have l : i ≠ plusRank p c := fun j => e (j ▸ t)
  have s : ¬plusJump p (plusRank p c) i := by
    rintro ⟨b,_,rfl⟩
    exact e (dvd_trans (dvd_mul_right _ _) t)
  simp [plusLayer,l,s]

theorem layer_mobius (hp : p.Prime) (u : 5 ≤ p) (g : Odd m) :
    ∑ i ∈ m.divisors, (μ (m/i):ℝ) * (plusTerm (c*i)).factorization p = plusLayer p c m := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun d j =>
    (μ d:ℝ)*((plusTerm (c*j)).factorization p:ℝ))]
  apply (sum_eq_iff_sum_mul_moebius_eq_on
    (f:=plusLayer p c) (g:=fun j => ((plusTerm (c*j)).factorization p : ℝ))
    {n : ℕ | Odd n} (fun _ _ h n => Odd.of_dvd_nat n h)).mp _ m g.pos g
  exact fun _ z l => layer_tally hp u z l
end FormalResearch.Discrete.Paths.Fan
