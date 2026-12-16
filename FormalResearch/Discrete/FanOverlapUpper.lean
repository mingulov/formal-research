import FormalResearch.Discrete.FanOverlapLow

/-!
# A single explicit universal bound from the overlap scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapPrice (δ K : ℝ) :=
  max 1 (max (4*(4*(((δ/4)/(2*K))⁻¹)^2)) (4*(2/δ*((δ/4)⁻¹)^2)))

theorem overlap_upper (r : OverlapRows A i j U W) (w : 0 < δ)
    (l : δ < 1) (c : 1 ≤ K)
    (bnd : overlapGauge δ K (U ∩ W).card U.card W.card) :
    Universal A (overlapPrice δ K) := by
  obtain ⟨x,Q,n,v,g,e,z⟩ := bnd
  intro V _ p R hp
  have pl : Paths.density p R ≤ 1 := Law.mass_one (block p) R
  rcases le_total (Paths.density p R) Q with t|t
  · have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le t
      (U.card-(U ∩ W).card)) (Nat.cast_nonneg W.card)).trans z
    exact enlarge (overlap_low_sampler r hp pl (by positivity : 0 < δ/4) (by linarith) c rfl b)
      ((le_max_left _ _).trans (le_max_right _ _))
  exact enlarge (overlap_high_sampler r hp w l n v e g t rfl)
    ((le_max_right _ _).trans (le_max_right _ _))

theorem overlap_crop (A : Pattern 2 I E) (S : Finset I) (i : I) :
    parents (crop A S) i = if i ∈ S then parents A i else ∅ := by
  ext k
  by_cases h : i ∈ S
  · rw [if_pos h]
    refine ⟨fun f => parents_crop _ _ _ f,?_⟩
    intro f
    obtain ⟨e,a,b⟩ := mem_row.mp f
    exact mem_row.mpr ⟨⟨e,a.symm ▸ h⟩,a,b⟩
  rw [if_neg h]
  constructor
  · intro f
    obtain ⟨e,a,_⟩ := mem_row.mp f
    exact (h (a ▸ e.property)).elim
  exact fun f => (notMem_empty _ f).elim

theorem overlap_core_pair (r : i ≠ j) (h : 1 ≤ (parents A i ∩ parents A j).card)
    (b : (core A).card ≤ 2) :
    core A = {i,j} := by
  obtain ⟨k,g⟩ := card_pos.mp h
  obtain ⟨u,v⟩ := mem_inter.mp g
  have a := (child_iff A k i).2 u
  have d := (child_iff A k j).2 v
  have t : k ∈ forks A := mem_filter.mpr
    ⟨mem_univ _,one_lt_card.mpr ⟨_,a,_,d,r⟩⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by simpa [r] using b)
  exact insert_subset (mem_biUnion.mpr ⟨k,t,a⟩)
    (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨k,t,d⟩))

theorem overlap_crop_rows (r : i ≠ j) (h : 1 ≤ (parents A i ∩ parents A j).card)
    (b : (core A).card ≤ 2) (z : (parents A i).card ≤ (parents A j).card) :
    OverlapRows (crop A (core A)) i j (parents A i) (parents A j) := by
  refine ⟨r,z,h,?_⟩
  intro k
  rw [overlap_crop,overlap_core_pair r h b]
  by_cases u : k = i <;> by_cases v : k = j <;> simp [u,v,r,r.symm]

end FormalResearch.Discrete.Paths.Fan
