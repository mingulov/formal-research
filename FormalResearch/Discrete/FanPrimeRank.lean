import FormalResearch.Discrete.FanPrimeLog

/-!
# The odd-multiple rank of apparition

On indices n=cj with j odd, prime p divides 3^n+2^n
just when the order of −(3/2)^c divides j.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

def plusRank (p c : ℕ) := orderOf (-(((3:ZMod p)*2⁻¹)^c))

theorem plus_large (hp : p.Prime) (z : 0 < n) (v : p ∣ plusTerm n) : 5 ≤ p := by
  have v₂ : p ≠ 2 := by
    rintro rfl
    have d := (Nat.dvd_add_iff_left (dvd_pow_self 2 z.ne')).mpr v
    exact (by decide : ¬2 ∣ 3) (hp.dvd_of_dvd_pow d)
  have v₃ : p ≠ 3 := by
    rintro rfl
    have d := (Nat.dvd_add_iff_right (dvd_pow_self 3 z.ne')).mpr v
    exact (by decide : ¬3 ∣ 2) (hp.dvd_of_dvd_pow d)
  have v₄ : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
  have t := hp.two_le
  omega

theorem plus_mod (hp : p.Prime) (u : 5 ≤ p) (j : ℕ) :
    p ∣ plusTerm j ↔ ((3:ZMod p)*2⁻¹)^j = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have n : (2:ZMod p) ≠ 0 := by
    have t : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp t)
  rw [← ZMod.natCast_eq_zero_iff]
  unfold plusTerm
  push_cast
  rw [mul_pow,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ n),neg_one_mul,
    eq_neg_iff_add_eq_zero]

theorem rank_iff (hp : p.Prime) (u : 5 ≤ p) (g : Odd j) :
    plusRank p c ∣ j ↔ p ∣ plusTerm (c*j) := by
  rw [plusRank,orderOf_dvd_iff_pow_eq_one,g.neg_pow,← pow_mul,plus_mod hp u,neg_eq_iff_eq_neg]

theorem rank_dvd (hp : p.Prime) (u : 5 ≤ p) (c : ℕ) : plusRank p c ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have n (v : ℕ) (g : 0 < v) (q : v < p) : (v:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff v p).mp (fun d => q.not_ge (Nat.le_of_dvd g d))
  have a : (2:ZMod p) ≠ 0 := by simpa using n 2 (by decide) (by omega)
  have b : (3:ZMod p) ≠ 0 := by simpa using n 3 (by decide) (by omega)
  exact ZMod.orderOf_dvd_card_sub_one
    (neg_ne_zero.mpr (pow_ne_zero c (mul_ne_zero b (inv_ne_zero a))))

theorem rank_pos (hp : p.Prime) (u : 5 ≤ p) (c : ℕ) : 0 < plusRank p c :=
  Nat.pos_of_dvd_of_pos (rank_dvd hp u c) (by omega)
end FormalResearch.Discrete.Paths.Fan
