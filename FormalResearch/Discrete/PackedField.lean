import FormalResearch.Discrete.PackedCurve

/-!
# Finite field instantiation

For every positive odd k, construct a vector law with normalized
return probability at most ℓ^(3ℓ) / 3^k.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


theorem three_odd (a : ℕ) : (3:ℕ)^(2*a+1) % 4 = 3 := by
  rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

theorem curve_bound (hl : l % 4 = 2) {k : ℕ} (a : ℕ) (h : k = 2*a+1) :
    ∃ p : Law (Signal (k*(2*l-1))), volume l p ≤ (l:ℝ)^(3*l) / 3^k := by
  let K := GaloisField 3 k
  let : Fintype K := Fintype.ofFinite _
  have kp : k ≠ 0 := by omega
  have E : Fintype.card K = 3^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ kp
  let β := (Module.finBasisOfFinrankEq Trice K (GaloisField.finrank 3 kp)).equivFun
  refine ⟨(uniform K).map (curve β l),(volume_bound β hl (by rw [E,h]; exact three_odd a)).trans_eq ?_⟩
  rw [E,Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_div_assoc,div_eq_div_iff
    (by positivity) (by positivity)]
  conv_rhs => rhs; rw [show 3*l = (2*l-1)+l+1 by omega,pow_succ,pow_add]
  ring

end FormalResearch.Discrete.Tight.Packed
