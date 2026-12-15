import FormalResearch.Discrete.FanPrimeLogSplit

/-!
# Only the largest prime can be imprimitive

If m=t p^k at a noninitial jump, then t divides p−1.
Every prime divisor of m is therefore at most p. The lone
logarithmic contribution is too small for the Möbius bound.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

theorem jump_largest (hp : p.Prime) (u : 5 ≤ p) (e : plusJump p (plusRank p c) m) :
    p ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p := by
  obtain ⟨k,z,rfl⟩ := e
  constructor
  · exact dvd_mul_of_dvd_right (dvd_pow_self _ z.ne') _
  intro q h l
  rcases h.dvd_mul.mp l with t|t
  · have g := Nat.le_of_dvd (by omega : 0 < p-1) (dvd_trans t (rank_dvd hp u c))
    omega
  exact ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow t)).le

theorem jump_small (hp : p.Prime) (u : 5 ≤ p) (z : 0 < c) (g : Odd m) (t : p ∣ m) :
    log p < c*(m.totient:ℝ) - 2 := by
  have v := Nat.le_of_dvd (Nat.totient_pos.mpr g.pos) (Nat.totient_dvd_of_dvd t)
  rw [Nat.totient_prime hp] at v
  have a : (p:ℝ) ≤ c*(m.totient:ℝ) + 1 := by
    exact_mod_cast (show p ≤ c*m.totient + 1 by nlinarith [show p ≤ m.totient+1 by omega])
  have b : (5:ℝ) ≤ p := by exact_mod_cast u
  have y := log_le_sub_one_of_pos (show (0:ℝ) < p/3 by linarith)
  rw [log_div (by linarith) (by norm_num)] at y
  linarith only [y,a,b,Real.log_three_lt_d9]

theorem rank_exists (z : 0 < c) (g : Odd m) (s : 2 ≤ c*m) :
    ∃ p ∈ (plusTerm (c*m)).primeFactors, plusRank p c = m := by
  have n : 2 ≤ c*m.totient := by
    by_cases q : 1 < c
    · nlinarith [Nat.totient_pos.mpr g.pos]
    have w : m.totient ≠ 1 := by
      intro l
      rcases Nat.totient_eq_one_iff.mp l with rfl|rfl
      · omega
      exact (by decide : ¬ Odd 2) g
    have := Nat.totient_pos.mpr g.pos
    nlinarith [show 2 ≤ m.totient by omega]
  have l := mob_lower z g.pos
  rw [mob_decompose z g] at l
  by_contra! h
  let T := (plusTerm (c*m)).primeFactors
  have t : ∃ p ∈ T, plusJump p (plusRank p c) m := by
    by_contra! v
    have u : ∑ p ∈ T, plusLayer p c m * log p = 0 := by
      apply sum_eq_zero
      intro p f
      simp [plusLayer,Ne.symm (h _ f),v p f]
    rw [u] at l
    linarith [show (2:ℝ) ≤ c*(m.totient:ℝ) by exact_mod_cast n]
  obtain ⟨p,v,b⟩ := t
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp v
  have u := plus_large hp (Nat.mul_pos z g.pos) d
  obtain ⟨f,w⟩ := jump_largest hp u b
  rw [sum_eq_single_of_mem p v] at l
  · simp [plusLayer,Ne.symm (h _ v),b] at l
    exact (jump_small hp u z g f).not_ge l.le
  intro q r e
  obtain ⟨hq,y,_⟩ := Nat.mem_primeFactors.mp r
  have t : ¬ plusJump q (plusRank q c) m := by
    intro i
    obtain ⟨a,j⟩ := jump_largest hq (plus_large hq (Nat.mul_pos z g.pos) y) i
    exact e (le_antisymm (w _ hq a) (j _ hp f))
  simp [plusLayer,Ne.symm (h q r),t]
end FormalResearch.Discrete.Paths.Fan
