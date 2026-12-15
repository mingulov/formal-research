import FormalResearch.Discrete.PackedPower

/-!
# Excess from any ternary vector law

A normalized return probability below one yields a positive excess.
No independence within one vector, full support, or attainment of
the threshold on a single finite graph is assumed.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {c : ℝ} (p : Law (Signal t))

def credit (r l : ℕ) (p : Law (Signal t)) :=
  ((r:ℝ)-2)*(-log (volume l p)) / (t*log 9)

theorem credit_threshold (hr : 3 ≤ r) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (h : c < credit r l p) :
    ((9:ℝ)^(s*t))^c < (volume l p ^ ((r-2)*s))⁻¹ := by
  have P := volume_pos l p
  have a : 0 < log 9 := Real.log_pos (by norm_num)
  rw [credit,lt_div_iff₀ (by positivity)] at h
  have b := mul_lt_mul_of_pos_right h (by positivity : 0 < (s:ℝ))
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow,Real.log_inv,Real.log_pow,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]
  linarith only [b]

theorem vector_witness (hr : 3 ≤ r) (hl : 2 ≤ l) (ht : 1 ≤ t)
    (hc : 0 ≤ c) (h : c < credit r l p) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ N : ℕ, DenseHit r l N c p₀ := by
  let s := r-1
  let D := (r-2)*s
  have P := volume_pos l p
  have ht0 := credit_threshold p hr ht (by unfold s; omega : 1 ≤ s) h
  obtain ⟨a,A⟩ := odd_scale r (s*t) (u:=1) (by positivity) ht0
  let q := 2*a+1
  let v := volume l p ^ q
  have ok : volume l (amplify p q) ≤ v := (volume_power p l q).le
  have vp : 0 < v := pow_pos P _
  have cost : 2 * r.factorial * v^D < (tax r/9^(s*(t*q))/4)^c * (1/4) := by
    rw [inv_pow,one_div,inv_inv,pow_right_comm (volume l p)] at A
    rw [← mul_assoc s]
    exact A
  have pos := tax_pos r
  refine ⟨tax r/9^(s*(t*q))/4,by positivity,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
  exact vector_host hr (by unfold s; omega : r = s+1) hc vp ok cost

theorem vector_excess (hr : 3 ≤ r) (hl : 2 ≤ l) (ht : 1 ≤ t) :
    credit r l p ≤ sidorenko r (l-2) - (r:ℝ)*l := by
  have h : 0 ≤ sidorenko r (l-2) - (r:ℝ)*l :=
    (mul_nonneg (by positivity) clockExcess_pos.le).trans (Star.excess_at_length hr hl).1
  by_contra! e
  obtain ⟨p₀,hp,N,W,_,_,G,hg,_,gp,_,_,b⟩ := vector_witness p hr hl ht h e
  rw [add_sub_cancel] at b
  exact b.not_ge (sidorenko_forall hg (by omega) (hp.trans_le gp) _)

end FormalResearch.Discrete.Tight.Packed
