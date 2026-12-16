import FormalResearch.Discrete.PackedAllowance

/-!
# Larger excess at lengths congruent to two modulo four

For fixed r and ℓ the field degree can grow through the odd
integers. The encoding loss is constant in this parameter.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {c : ℝ}

theorem moment_threshold (hr : 3 ≤ r) (hl : 2 ≤ l)
    (h : c < ((r:ℝ)-2)/(2*(2*l-1))) (hs : 1 ≤ s) :
    ((9:ℝ)^(s*(2*l-1)))^c < (3:ℝ)^((r-2)*s) := by
  have lp : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  have sp : 0 < (s:ℝ) := by positivity
  have b := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by linarith)).mp h) sp
  rw [show (9:ℝ) = 3^2 by norm_num,← pow_mul,← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast 3 ((r-2)*s)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*l),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_ofNat]
  linarith only [b]

theorem moment_witness (hr : 3 ≤ r) (hl : l % 4 = 2) (hc : 0 ≤ c)
    (h : c < ((r:ℝ)-2)/(2*(2*l-1))) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ N : ℕ, DenseHit r l N c p₀ := by
  let s := r-1
  let D := (r-2)*s
  have ll : 2 ≤ l := by omega
  have h0 := moment_threshold hr ll h (by unfold s; omega : 1 ≤ s)
  obtain ⟨a,A⟩ := odd_scale r (s*(2*l-1)) (u:=((l:ℝ)^(3*l))^D)
    (by positivity) h0
  obtain ⟨p,hp⟩ := curve_bound hl a rfl
  have P := tax_pos r
  let t := (2*a+1)*(2*l-1)
  have cost : 2 * r.factorial * ((l:ℝ)^(3*l) / 3^(2*a+1))^D <
      (tax r/9^(s*t)/4)^c * (1/4) := by
    rw [div_pow,pow_right_comm (3:ℝ),show s*t = s*(2*l-1)*(2*a+1) by unfold t; ring]
    exact A
  refine ⟨tax r/9^(s*t)/4,by positivity,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' ll
  exact vector_host hr (by unfold s; omega : r = s+1) hc (by positivity) hp cost

theorem moment_excess (hr : 3 ≤ r) (hl : l % 4 = 2) :
    ((r:ℝ)-2)/(2*(2*l-1)) ≤ sidorenko r (l-2) - (r:ℝ)*l := by
  have h : 0 ≤ sidorenko r (l-2) - (r:ℝ)*l :=
    (mul_nonneg (by positivity) clockExcess_pos.le).trans (Star.excess_at_length hr (by omega)).1
  by_contra! e
  obtain ⟨p,hp,N,W,_,_,G,hg,_,gp,_,_,b⟩ := moment_witness hr hl h e
  rw [add_sub_cancel] at b
  exact b.not_ge (sidorenko_forall hg (by omega) (hp.trans_le gp) _)

theorem doubled_rank (hr : 3 ≤ r) :
    2*(r:ℝ) + ((r:ℝ)-2)/6 ≤ sidorenko r 0 := by
  have a := moment_excess (l:=2) hr (by decide)
  norm_num at a
  linarith

end FormalResearch.Discrete.Tight.Packed
