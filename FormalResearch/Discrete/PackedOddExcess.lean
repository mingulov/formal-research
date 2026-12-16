import FormalResearch.Discrete.PackedOddField

/-!
# Tight-cycle excess for every odd number of rounds

For r≥3 and odd ℓ≥3 the excess is at least (r−2)/(8ℓ−2).
As before each strict threshold has an actual finite witness.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {r l : ℕ} {c : ℝ}

theorem odd_moment_witness (hr : 3 ≤ r) (hl : 3 ≤ l) (o : Odd l)
    (hc : 0 ≤ c) (h : c < ((r:ℝ)-2)/(8*l-2)) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ N : ℕ, DenseHit r l N c p₀ := by
  let s := r-1
  let D := (r-2)*s
  have h0 : ((9:ℝ)^(s*(4*l-1)))^c < (3:ℝ)^D := by
    rw [show 4*l = 2*(2*l) by omega]
    refine moment_threshold hr (by omega) ?_ (by unfold s; omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*(2*(2*l)-1) = 8*l-2 by ring]
    exact h
  obtain ⟨a,A⟩ := odd_scale r (s*(4*l-1)) (u:=((l:ℝ)^(3*l))^D) (by positivity) h0
  obtain ⟨p,hp⟩ := odd_curve_bound o (show 0 < 2*a+1 by omega)
  have P := tax_pos r
  let t := (2*a+1)*(4*l-1)
  have cost : 2 * r.factorial * ((l:ℝ)^(3*l) / 3^(2*a+1))^D <
      (tax r/9^(s*t)/4)^c * (1/4) := by
    rw [div_pow,pow_right_comm (3:ℝ),show s*t = s*(4*l-1)*(2*a+1) by unfold t; ring]
    exact A
  refine ⟨tax r/9^(s*t)/4,by positivity,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
  exact vector_host hr (by unfold s; omega : r = s+1) hc (by positivity) hp cost

theorem odd_moment_excess (hr : 3 ≤ r) (hl : 3 ≤ l) (o : Odd l) :
    ((r:ℝ)-2)/(8*l-2) ≤ sidorenko r (l-2) - (r:ℝ)*l := by
  have h : 0 ≤ sidorenko r (l-2) - (r:ℝ)*l :=
    (mul_nonneg (by positivity) clockExcess_pos.le).trans (Star.excess_at_length hr (by omega)).1
  by_contra! e
  obtain ⟨p,hp,N,W,_,_,G,hg,_,gp,_,_,b⟩ := odd_moment_witness hr hl o h e
  rw [add_sub_cancel] at b
  exact b.not_ge (sidorenko_forall hg (by omega) (hp.trans_le gp) _)

theorem tripled_rank (hr : 3 ≤ r) :
    3*(r:ℝ) + ((r:ℝ)-2)/22 ≤ sidorenko r 1 := by
  have a := odd_moment_excess hr (by decide : 3 ≤ 3) (by decide)
  norm_num at a
  linarith

theorem nonfour_excess (hr : 3 ≤ r) (hl : 2 ≤ l) (o : l % 4 ≠ 0) :
    ((r:ℝ)-2)/(8*l-2) ≤ sidorenko r (l-2) - (r:ℝ)*l := by
  by_cases e : l % 4 = 2
  · have f : (3:ℝ) ≤ r := by exact_mod_cast hr
    have g : (2:ℝ) ≤ l := by exact_mod_cast hl
    exact (div_le_div_of_nonneg_left (by linarith) (by linarith)
      (by linarith)).trans (moment_excess hr e)
  exact odd_moment_excess hr (by omega) (Nat.odd_iff.mpr (by omega))

end FormalResearch.Discrete.Tight.Packed
