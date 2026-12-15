import FormalResearch.Discrete.FanPrimeRank

/-!
# Counting all the valuation jumps

Once the first divisor is reached, LTE adds an extra
unit exactly at every positive prime-power multiple.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

def plusJump (p t j : ℕ) := ∃ k : ℕ, 0 < k ∧ j = t*p^k

def plusLayer (p c j : ℕ) :=
  (if j = plusRank p c then ((plusTerm (c*j)).factorization p:ℝ) else 0) +
  (if plusJump p (plusRank p c) j then (1:ℝ) else 0)

theorem jump_count (hp : p.Prime) (z : 0 < t) (u : 0 < n) :
    #((t*n).divisors.filter (plusJump p t)) = n.factorization p := by
  let f (k : ℕ) := t*p^k
  have v : Function.Injective f := by
    intro i j h
    exact (pow_right_strictMono₀ hp.one_lt).injective (Nat.eq_of_mul_eq_mul_left z h)
  have w : (t*n).divisors.filter (plusJump p t) =
      (Icc 1 (n.factorization p)).image f := by
    ext j
    rw [mem_filter,Nat.mem_divisors,mem_image]
    constructor
    · rintro ⟨⟨d,_⟩,k,q,rfl⟩
      exact ⟨k,mem_Icc.mpr ⟨q,(hp.pow_dvd_iff_le_factorization u.ne').mp
        (Nat.dvd_of_mul_dvd_mul_left z d)⟩,rfl⟩
    rintro ⟨k,v,rfl⟩
    obtain ⟨a,b⟩ := mem_Icc.mp v
    exact ⟨⟨mul_dvd_mul_left _ ((hp.pow_dvd_iff_le_factorization u.ne').mpr b),
      (Nat.mul_pos z u).ne'⟩,k,a,rfl⟩
  rw [w,card_image_of_injective _ v,Nat.card_Icc]
  omega

theorem jump_tally (hp : p.Prime) (u : 5 ≤ p) (z : 0 < n) :
    let t := plusRank p c
    ∑ j ∈ (t*n).divisors, plusLayer p c j =
      ((plusTerm (c*t)).factorization p:ℝ) + n.factorization p := by
  intro t
  have l : 0 < t := rank_pos hp u _
  unfold plusLayer
  rw [sum_add_distrib,← sum_filter (p:=plusJump p t),sum_const,nsmul_eq_mul,mul_one,jump_count hp l z]
  have e : t ∈ (t*n).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos l z).ne'⟩
  rw [sum_ite_eq',if_pos e]
end FormalResearch.Discrete.Paths.Fan
