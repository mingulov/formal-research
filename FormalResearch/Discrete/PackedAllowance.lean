import FormalResearch.Discrete.PackedVector

/-!
# Producing finite hosts from a vector budget

First fix a vector law and its dimension. Then enlarge the ID
alphabet. The vector distribution is used for both means.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {c v : ℝ}

theorem vector_host (hr : 3 ≤ r) (hs : r = s+1) (hc : 0 ≤ c)
    {p : Law (Signal t)} (hv : 0 < v) (price : volume (m+2) p ≤ v)
    (cost : 2 * r.factorial * v^((r-2)*s) < (tax r/9^(s*t)/4)^c * (1/4)) :
    ∃ N : ℕ, DenseHit r (m+2) N c (tax r/9^(s*t)/4) := by
  obtain ⟨M,hm,hM⟩ := linear_tail r (charge_one r)
    (show 0 < v^((r-2)*s) / ((9:ℝ)^(r-1))^(s*t) by positivity)
  let A := M + 2*r^3
  have ap : 0 < A := by unfold A; omega
  let : NeZero (A*(m+2)) := ⟨by positivity⟩
  let J := ZMod (A*(m+2))
  have card : Fintype.card J = A*(m+2) := ZMod.card _
  let f : LayoutOf (r-3) s := layoutOf (by omega)
  have size : shades r (m+2) ≤ Fintype.card J := by
    rw [card]; exact Nat.mul_le_mul_right _ (show 2*r^3 ≤ A by unfold A; omega)
  have tail := hM (m+2) J ((Nat.mul_le_mul_right _ (show M ≤ A by unfold A; omega)).trans_eq card.symm)
  exact ⟨_,budget_witness (by omega) hc (vector_budget f hs J price) size tail cost⟩

theorem odd_scale (r d : ℕ) {b u : ℝ} (hb : 0 < b)
    (h : ((9:ℝ)^d)^c < b) :
    ∃ a : ℕ, 2 * r.factorial * (u / b^(2*a+1)) <
      (tax r / 9^(d*(2*a+1)) / 4)^c * (1/4) := by
  have P := tax_pos r
  have high : 1 < b / ((9:ℝ)^d)^c := (one_lt_div (by positivity)).mpr h
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (8 * r.factorial * u / (tax r/4)^c) high
  refine ⟨a,?_⟩
  have t := ha.trans_le (pow_le_pow_right₀ high.le (by omega : a ≤ 2*a+1))
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at t
  have e : ((9:ℝ)^(d*(2*a+1)))^c = (((9:ℝ)^d)^c)^(2*a+1) := by
    rw [pow_mul,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [div_right_comm,Real.div_rpow (by positivity) (by positivity),e,
    div_mul_eq_mul_div,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]

end FormalResearch.Discrete.Tight.Packed
