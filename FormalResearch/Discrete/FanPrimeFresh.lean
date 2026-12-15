import FormalResearch.Discrete.FanPrimeLast

/-!
# A primitive prime for every 3^n + 2^n

A prime at the last odd rank cannot occur at a different
two-part. This is the special case of the classical primitive
divisor theorem needed for exact price decoding.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

theorem parity_lock {w : ZMod p} (u : (-1:ZMod p) ≠ 1)
    (a : w^n = -1) (b : w^j = -1) (e : Even n) : Even j := by
  rcases Nat.even_or_odd j with t|t
  · exact t
  have v : (w^n)^j = (w^j)^n := by rw [← pow_mul,← pow_mul,mul_comm]
  rw [a,b,t.neg_pow,e.neg_pow,one_pow,one_pow] at v
  exact False.elim (u v)

theorem power_lock (k : ℕ) {w : ZMod p} (u : (-1:ZMod p) ≠ 1)
    (a : w^(2^k*m) = -1) (b : w^j = -1) : 2^k ∣ j := by
  induction k generalizing w j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at a
    obtain ⟨l,rfl⟩ := parity_lock u a b (even_two.mul_right _)
    rw [← two_mul,pow_mul] at b
    rw [pow_mul] at a
    rw [pow_succ',← two_mul]
    exact mul_dvd_mul_left _ (ih a b)

/-- A prime divisor new among **all** earlier terms of the plus sequence. -/
theorem plus_primitive (n : ℕ) (h : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ plusTerm n ∧ ∀ j, 0 < j → j < n → ¬p ∣ plusTerm j := by
  by_cases e : n = 1
  · subst n
    exact ⟨5,by decide,le_rfl,by decide,fun j a b => by omega⟩
  obtain ⟨k,m,g,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' 2 (by decide)
  have f : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨p,v,z⟩ := rank_exists (by positivity) f (show 2 ≤ 2^k*m by omega)
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp v
  have r := plus_large hp h d
  refine ⟨p,hp,r,d,?_⟩
  intro j u t q
  have v : (-1:ZMod p) ≠ 1 := by
    intro w
    have e : (2:ZMod p) = 0 := by
      calc
        (2:ZMod p) = -1+1 := by rw [w]; norm_num
        _ = 0 := neg_add_cancel _
    have s := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
    have l := Nat.le_of_dvd (by decide : 0 < 2) s
    omega
  have a := (plus_mod hp r _).mp d
  have b := (plus_mod hp r _).mp q
  obtain ⟨i,rfl⟩ := power_lock k v a b
  rw [pow_mul] at a b
  have o : Odd i := by
    rcases Nat.even_or_odd i with l|l
    · exact False.elim ((Nat.not_even_iff_odd.mpr f) (parity_lock v b a l))
    exact l
  have w := (rank_iff (c:=2^k) hp r o).mpr q
  rw [z] at w
  exact t.not_ge (Nat.mul_le_mul_left _ (Nat.le_of_dvd o.pos w))
end FormalResearch.Discrete.Paths.Fan
