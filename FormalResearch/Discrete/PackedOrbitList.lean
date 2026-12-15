import FormalResearch.Discrete.PackedOrbitPowers

/-!
# A returning root-of-unity configuration for every compatible length
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {b l : ℕ}
  {u : Kˣ} {z : K}

omit [CharP K 3] in
theorem orbit_unity (a : orderOf u = b) : (u:K)^b = 1 := by
  rw [← Units.val_pow_eq_pow_val,← a,pow_orderOf_eq_one,Units.val_one]

omit [CharP K 3] in
theorem orbit_vanish (a : orderOf u = b) {j : ℕ} (h : 0 < j) (r : j < b) :
    ∑ i : Fin b, ((u:K)^j)^i.val = 0 := by
  have w : (u:K)^j ≠ 1 := by
    intro e
    have t : u^j = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using e)
    exact (Nat.le_of_dvd h (orderOf_dvd_iff_pow_eq_one.mpr t)).not_gt (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun i => ((u:K)^j)^i)]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr w)
  rw [geom_sum_mul,pow_right_comm,orbit_unity a,one_pow,sub_self]

def orbitList (u : Kˣ) (z : K) (b : ℕ) : Fin (b+1) → K :=
  Fin.cons (0:K) (fun i : Fin b => z*(u:K)^i.val)

omit [CharP K 3] in
theorem orbit_sum (u : Kˣ) (z : K) (b : ℕ) {j : ℕ} (h : 0 < j) :
    ∑ i, (orbitList u z b i)^j = z^j * ∑ i : Fin b, ((u:K)^j)^i.val := by
  simp only [Fin.sum_univ_succ,orbitList,Fin.cons_zero,Fin.cons_succ,
    zero_pow h.ne',zero_add,mul_sum,mul_pow]
  exact sum_congr rfl fun _ _ => congrArg (z^j * ·) (pow_right_comm _ _ _)

theorem orbit_moments (a : orderOf u = b) (e : 3*l = b+1) :
    Moments (orbitList u z b) := by
  intro j h
  rw [Fintype.card_fin] at h
  by_cases c : j=0
  · simp only [c,pow_zero,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← e,Nat.cast_mul,Nat.cast_ofNat,
      show (3:K) = 0 by simpa using CharP.cast_eq_zero K 3,zero_mul]
  rw [orbit_sum _ _ _ (by omega),orbit_vanish a (by omega) (by omega),mul_zero]

theorem orbit_last (a : orderOf u = b) (e : 3*l = b+1) :
    ∑ i, (orbitList u z b i)^b = -z^b := by
  have c : (b:K) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,← e,Nat.cast_mul,Nat.cast_ofNat,
      show (3:K)=0 by simpa using CharP.cast_eq_zero K 3,zero_mul]
  rw [orbit_sum _ _ _ (by omega)]
  simp only [orbit_unity a,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    c,mul_one,mul_neg_one]

theorem orbit_injective (a : orderOf u = b) (e : 3*l = b+1) (p : z ≠ 0) :
    Function.Injective (orbitList u z b) := by
  apply plane_injective (orbit_moments a e)
  rw [Fintype.card_fin,Nat.add_sub_cancel,orbit_last a e]
  exact neg_ne_zero.mpr (pow_ne_zero _ p)

end FormalResearch.Discrete.Tight.Packed
