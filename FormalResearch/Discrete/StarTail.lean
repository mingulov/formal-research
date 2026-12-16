import FormalResearch.Discrete.StarSwap

/-!
# An exponential tail bound from disjoint witnesses

A finite geometric estimate for the weighted cost of a rare event.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {U J A : Type} [DecidableEq U] [DecidableEq A]


theorem short_geom {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 1/2) (n : ℕ) :
    (∑ i ∈ range n, a^(i+1)) ≤ 2*a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [sum_range_succ']
    have eq (i : ℕ) : a^(i+1+1) = a^(i+1)*a := pow_succ _ _
    simp only [eq,← sum_mul,zero_add,pow_one]
    nlinarith [mul_le_mul_of_nonneg_right ih ha]

variable [Fintype U] [Fintype J] [Nonempty J]
variable {D : A → Finset U} {P : A → (U → J) → Prop}

theorem weighted_tail (read : ∀ a, Reads (D a) (P a)) (s : Finset A) (B : (U → J) → ℕ)
    (L : ℕ) (cover : ∀ x, 0 < B x → ∃ k < s.card, B x ≤ L*(k+1) ∧ ExistsPack D P s (k+1) x)
    {c : ℝ} (hc : 1 ≤ c)
    (small : c^L * (∑ a ∈ s, (uniform (U → J)).mass (P a)) ≤ 1/2) :
    (uniform (U → J)).av (fun x => if 0 < B x then c^(B x) else 0) ≤
      2 * (c^L * (∑ a ∈ s, (uniform (U → J)).mass (P a))) := by
  let u := uniform (U → J)
  let t := ∑ a ∈ s, u.mass (P a)
  have cp : 0 < c := by linarith
  have tp : 0 ≤ t := sum_nonneg fun _ _ => u.mass_nonneg _
  let f (x : U → J) (i : ℕ) :=
    (c^L)^(i+1) * if ExistsPack D P s (i+1) x then (1:ℝ) else 0
  have low (x : U → J) (i : ℕ) : 0 ≤ f x i := by
    unfold f
    split <;> positivity
  have pt (x : U → J) : (if 0 < B x then c^(B x) else 0) ≤
      ∑ i ∈ range s.card, f x i := by
    split
    next h =>
      obtain ⟨k,hk,hb,hit⟩ := cover x h
      refine le_trans ?_ (single_le_sum (fun i _ => low x i) (mem_range.mpr hk))
      unfold f
      rw [if_pos hit,mul_one,← pow_mul]
      exact pow_le_pow_right₀ hc hb
    exact sum_nonneg fun i _ => low x i
  have swap : u.av (fun x => ∑ i ∈ range s.card, f x i) =
      ∑ i ∈ range s.card, u.av (fun x => f x i) := by
    simp only [Law.av,mul_sum]
    rw [sum_comm]
  refine (u.av_le pt).trans (swap.trans_le (le_trans ?_
    (short_geom (mul_nonneg (pow_nonneg cp.le _) tp) small s.card)))
  apply sum_le_sum
  intro i _
  rw [mul_pow]
  unfold f
  rw [Law.av_scale]
  exact mul_le_mul_of_nonneg_left (pack_mass read s (i+1)) (by positivity)

end FormalResearch.Discrete.Tight.Star
