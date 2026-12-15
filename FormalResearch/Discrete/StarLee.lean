import FormalResearch.Discrete.StarLower

/-!
# No additive constant independent of the uniformity

The threshold for r depends on the proposed correction but not on
cycle length. Failure is witnessed by ordinary finite simple hosts.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset Filter
open scoped Classical Topology

variable {k r d e l m q : ℕ} {J : Type}

theorem excess_at_length (hr : 3 ≤ r) (hl : 2 ≤ l) :
    (((r-1)/2:ℕ):ℝ)*clockExcess ≤ sidorenko r (l-2) - (r:ℝ)*l ∧
    sidorenko r (l-2) - (r:ℝ)*l ≤ (r+3:ℝ)*2^(r-2) - 2*r := by
  have v := (tight_excess hr (l-2)).2
  rw [Nat.cast_sub hl,Nat.cast_ofNat,sub_add_cancel] at v
  exact v

/-- For every smaller nonnegative correction there is a finite
positive-density counterexample to the corresponding power inequality. -/
theorem finite_witness (hr : 3 ≤ r) (hl : 2 ≤ l)
    {c : ℝ} (hc : 0 ≤ c) (h : c < (((r-1)/2:ℕ):ℝ)*clockExcess) :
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

theorem linear_lower (hr : 3 ≤ r) (m : ℕ) :
    ((r:ℝ)-2)*clockExcess/2 ≤ sidorenko r m - (r:ℝ)*(m+2) := by
  have n : (r:ℝ) ≤ 2*(((r-1)/2:ℕ):ℝ)+2 := by exact_mod_cast (show r ≤ 2*((r-1)/2)+2 by omega)
  refine le_trans ?_ (tight_excess hr m).2.1
  linarith only [mul_le_mul_of_nonneg_right n clockExcess_pos.le]

theorem threshold (c : ℝ) :
    ∃ R : ℕ, 3 ≤ R ∧ ∀ r : ℕ, R ≤ r → c < (((r-1)/2:ℕ):ℝ)*clockExcess := by
  obtain ⟨n,g⟩ := exists_nat_gt (c/clockExcess)
  refine ⟨2*n+3,by omega,fun r h => ?_⟩
  apply (div_lt_iff₀ clockExcess_pos).mp
  exact g.trans_le (by exact_mod_cast (show n ≤ (r-1)/2 by omega))

theorem excess_diverges (length : ℕ → ℕ) :
    Tendsto (fun r => sidorenko r (length r) - (r:ℝ)*((length r:ℝ)+2)) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  obtain ⟨R,a,b⟩ := threshold c
  exact (eventually_ge_atTop R).mono fun r hr =>
    (b r hr).le.trans (tight_excess (a.trans hr) (length r)).2.1

theorem no_uniform_correction {c : ℝ} (hc : 0 ≤ c) :
    ∃ R : ℕ, 3 ≤ R ∧ ∀ r : ℕ, R ≤ r → ∀ l : ℕ, 2 ≤ l →
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
        (∀ e ∈ G, e.card = r) ∧ 0 < edgeD r G ∧ edgeD r G < 1 ∧
        0 < cycleD r (l-2) G ∧ cycleD r (l-2) G < edgeD r G ^ ((r:ℝ)*l + c) := by
  obtain ⟨R,a,b⟩ := threshold c
  exact ⟨R,a,fun r h _ hl => finite_witness (a.trans h) hl hc (b r h)⟩

end FormalResearch.Discrete.Tight.Star
