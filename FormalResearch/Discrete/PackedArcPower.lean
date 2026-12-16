import FormalResearch.Discrete.PackedArcRoots

/-!
# Orthogonality over the full field including zero
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {a b n : ℕ} (q : Fintype.card K=729)

omit [CharP K 3] in
theorem arc_eq_power (q : Fintype.card K=729) (x : K) (p : 0<a) (t : 0<b)
    (h : a%728=b%728) : x^a=x^b := by
  by_cases e : x=0
  · rw [e,zero_pow p.ne',zero_pow t.ne']
  have v : x^728=1 := by simpa only [q] using FiniteField.pow_card_sub_one_eq_one x e
  have g (m : ℕ) : x^m=x^(m%728) := by
    conv_lhs => rw [← Nat.mod_add_div m 728,pow_add,pow_mul,v,one_pow,mul_one]
  rw [g a,g b,h]

omit [CharP K 3] in
theorem arc_power_vanish (q : Fintype.card K=729) (p : ¬728∣n) :
    ∑ x : K, x^n = 0 := by
  obtain ⟨g,u⟩ := orbit_generator K
  have w : (g:K)^n≠1 := by
    intro e
    have f : g^n=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using e)
    have d := orderOf_dvd_iff_pow_eq_one.mpr f
    rw [u,q] at d
    exact p d
  have d : ∑ x : K, ((g:K)*x)^n = ∑ x : K, x^n :=
    Fintype.sum_equiv (Equiv.mulLeft₀ _ g.ne_zero) _ _ (fun _ => rfl)
  simp only [mul_pow,← mul_sum] at d
  exact (mul_eq_zero.mp (show ((g:K)^n-1)*(∑ x : K, x^n)=0 by
    rw [sub_mul,one_mul,d,sub_self])).resolve_left (sub_ne_zero.mpr w)

include q in
theorem arc_power_sum (p : 0<n) :
    ∑ x : K, x^n = if 728∣n then -1 else 0 := by
  split
  · next e =>
    have u : ∀ x : K, x≠0 → x^n=1 := by
      intro x h
      obtain ⟨m,rfl⟩ := e
      rw [pow_mul,show x^728=1 by simpa only [q] using FiniteField.pow_card_sub_one_eq_one x h,
        one_pow]
    rw [← add_sum_erase _ _ (mem_univ (0:K)),zero_pow p.ne',zero_add,
      sum_congr rfl (fun x hx => u x (ne_of_mem_erase hx)),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,q,nsmul_eq_mul,mul_one]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ,CharP.cast_eq_mod K 3]
    exact Nat.cast_zero
  next e => exact arc_power_vanish q e

end FormalResearch.Discrete.Tight.Packed
