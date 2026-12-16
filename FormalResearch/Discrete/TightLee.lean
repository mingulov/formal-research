import FormalResearch.Discrete.ClockLower

/-!
# Consequences in the original normalization

The supremum need not be attained. Strictly below the uniform excess
there is an actual finite witness, not merely a limiting random model.
For Lee §6 we use ℓ as the input length factor, not the offset ℓ-2.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset Filter
open scoped Classical Topology

variable {r l : ℕ}

theorem excess_at_length (hr : 3 ≤ r) (hl : 2 ≤ l) :
    clockExcess ≤ sidorenko r (l-2) - (r:ℝ)*l ∧
    sidorenko r (l-2) - (r:ℝ)*l ≤ (r+3:ℝ)*2^(r-2) - 2*r := by
  have v := (tight_excess hr (l-2)).2
  rw [Nat.cast_sub hl,Nat.cast_ofNat,sub_add_cancel] at v
  exact v

/-- For every smaller nonnegative correction there is a finite
positive-density counterexample to the corresponding power inequality. -/
theorem finite_witness (hr : 3 ≤ r) (hl : 2 ≤ l)
    {c : ℝ} (hc : 0 ≤ c) (h : c < clockExcess) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
      (∀ e ∈ G, e.card = r) ∧ 0 < edgeD r G ∧ edgeD r G < 1 ∧
      0 < cycleD r (l-2) G ∧ cycleD r (l-2) G < edgeD r G ^ ((r:ℝ)*l + c) := by
  have small : (r:ℝ)*l + c < sidorenko r (l-2) := by
    linarith [(excess_at_length hr hl).1]
  have v : ∃ s ∈ spectrum r (l-2), (r:ℝ)*l + c < s := by
    by_contra! h'
    exact small.not_ge (Real.sSup_le h' (by positivity))
  obtain ⟨s,⟨_,W,fw,nw,G,hg,hgpos,e⟩,hs⟩ := v
  have hspos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hp : 0 < edgeD r G := by
    apply lt_of_le_of_ne (by unfold edgeD; positivity)
    intro z
    rw [e,← z,Real.zero_rpow hspos.ne'] at hgpos
    exact lt_irrefl _ hgpos
  have lt := edgeD_lt hg (by omega)
  exact ⟨W,fw,nw,G,hg,hp,lt,hgpos,e.trans_lt (Real.rpow_lt_rpow_of_exponent_gt hp lt hs)⟩

/-- The leading coefficient is r for every fixed uniformity r ≥ 3. -/
theorem tight_leading (hr : 3 ≤ r) :
    Tendsto (fun l : ℕ => sidorenko r (l-2) / l) atTop (𝓝 (r:ℝ)) := by
  let c : ℝ := (r+3:ℝ)*2^(r-2) - 2*r
  have lim : Tendsto (fun l : ℕ => c / (l:ℝ)) atTop (𝓝 0) := by
    have t : Tendsto (fun l : ℕ => (l:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using t.inv_tendsto_atTop.const_mul c
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · refine eventually_atTop.mpr ⟨2, fun l hl => ?_⟩
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    linarith [(excess_at_length hr hl).1,clockExcess_pos]
  refine eventually_atTop.mpr ⟨2, fun l hl => ?_⟩
  have lp : 0 < (l:ℝ) := by positivity
  rw [show sidorenko r (l-2) / l - (r:ℝ) = (sidorenko r (l-2) - (r:ℝ)*l)/l by field_simp,
    div_le_div_iff_of_pos_right lp]
  exact (excess_at_length hr hl).2

/-- Lee, Conjecture 6.1 (v2, page 19), in the equivalent limit form. -/
theorem lee_61 :
    Tendsto (fun l : ℕ => sidorenko 3 (l-2) / l) atTop (𝓝 3) := by
  simpa only [Nat.cast_ofNat] using tight_leading (r:=3) le_rfl

/-- Lee, Conjecture 6.2: a multiplicative constant chosen before ℓ. -/
theorem lee_62 (hr : 4 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ, 2 ≤ l → sidorenko r (l-2) ≤ K * r * l := by
  let a := (r+3:ℝ)*2^(r-2)
  have rp : 0 < (r:ℝ) := by positivity
  have ap : 0 < a := by unfold a; positivity
  refine ⟨a/(2*r), by positivity, ?_⟩
  intro l hl
  have h := (excess_at_length (r:=r) (by omega) hl).2
  have hp : 0 < a - 2*r := clockExcess_pos.trans_le
    ((excess_at_length (r:=r) (by omega) hl).1.trans h)
  have lp : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  rw [show a/(2*r)*r = a/2 by field_simp]
  change sidorenko r (l-2) - (r:ℝ)*l ≤ a - 2*r at h
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr lp)]

end FormalResearch.Discrete.Tight
