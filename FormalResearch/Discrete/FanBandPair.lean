import FormalResearch.Discrete.FanBandColour

/-!
# A factor of four per scale class for arbitrary unions of double rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

theorem band_pair (r : Rectangle A U J) (hd : J.card = 2)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    Atomic A p R (bandQuotient P U.card) := by
  have h : 1 ≤ U.card := card_pos.mpr r.1
  have b : 0 < bandTank P (2*U.card) := zero_lt_one.trans_le (band_tank hp pl.le _).1
  have z : 0 < Paths.density p R := by rwa [e]
  rcases band_pair_step hp pl h with l|m|⟨s,t⟩
  · refine enlarge (rect_atomic_at r hd.ge z (pow_pos hp U.card) ?_) ((le_div_iff₀ b).mpr l)
    apply clip_average (L:=P^U.card*2) z
    rw [hd,e]
    simpa using power_line (d:=2) le_rfl (pow_pos hp U.card) (pow_le_one₀ hp.le pl.le)
  · exact enlarge (two_rows r hd p R z) ((le_div_iff₀ b).mpr m)
  refine enlarge (density_upper r s hd.ge hp pl p R e) (le_trans ?_ ((le_div_iff₀ b).mpr t))
  rw [hd,capAt]
  have a := (gap_spec s (d:=2) le_rfl hp).2
  norm_num at a
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le
    (sub_pos.mpr (pow_lt_one₀ hp.le pl (by omega : U.card ≠ 0)))
    (sub_le_sub_left (a.trans_le (mul_le_of_le_one_left (pow_nonneg hp.le _)
      (shape_bounds (width_pos s le_rfl)).2)) 1)

theorem band_pairs_upper (g : parallelRows A) (b : ∀ i, (children A i).card ≤ 2)
    (z : bandLimit (sheetSets A) sheetSize B) : Universal A ((4:ℝ)^B) := by
  intro V _ p R hp
  let P := Paths.density p R
  rcases (Law.mass_one (block p) R).eq_or_lt with h|pl
  · exact enlarge (full_atomic A h) (one_le_pow₀ (by norm_num))
  let c := fun U => if 2 ≤ (rowGroup A U).card then bandQuotient P U.card else 1
  have q (U) (h : U ∈ sheetAll A) : Atomic (crop A (rowGroup A U)) p R (c U) := by
    unfold c
    split
    · exact band_pair (sheet_rect h) (le_antisymm (sheet_bound b h) (by assumption)) hp pl rfl
    apply unit_law _ p R hp
    intro a f _
    exact card_le_one_iff.mp (by omega : (rowGroup A U).card ≤ 1) a.property f.property
  obtain ⟨μ,a,u⟩ := sheet_paste g hp pl rfl q _ (Subset.refl _)
  have m : ∏ U ∈ sheetSets A, bandQuotient P U.card ≤ (4:ℝ)^B :=
    band_telescope hp pl.le card z fun U h =>
      card_pos.mpr (mem_filter.mp (mem_filter.mp h).1).2.1
  rw [sheetSets,prod_filter] at m
  exact enlarge ⟨μ,fun x hx v => a x hx v (sheet_active A v),u⟩ m

theorem unbounded_core (n : ℕ) :
    (core (bandComb n)).card = n*2 ∧ (∀ i, (children (bandComb n) i).card = 2) ∧
    Universal (bandComb n) 4 := by
  refine ⟨band_comb_core n,band_branches,?_⟩
  intro V _ p R hp
  simpa only [pow_one] using band_pairs_upper (band_separate n) (fun i => (band_branches i).le)
    (band_comb_load n) p R hp

end FormalResearch.Discrete.Paths.Fan
