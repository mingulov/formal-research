import FormalResearch.Discrete.FanOverlapUpper

/-!
# Uniform boundedness with at most two exceptional rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- Only pairs of distinct, overlapping rows in nondecreasing size order. -/
def overlapPairs (A : Pattern 2 I E) (δ K : ℝ) :=
  ∀ i j, i ≠ j → 1 ≤ (parents A i ∩ parents A j).card →
    (parents A i).card ≤ (parents A j).card →
    overlapGauge δ K (parents A i ∩ parents A j).card (parents A i).card (parents A j).card

theorem overlap_find (h : ¬ WithoutFork A) :
    ∃ i j, i ≠ j ∧ 1 ≤ (parents A i ∩ parents A j).card ∧
      (parents A i).card ≤ (parents A j).card := by
  unfold WithoutFork at h
  push Not at h
  obtain ⟨e,f,d,r⟩ := h
  have u : A 1 e ∈ parents A (A 0 e) := mem_row.mpr ⟨e,rfl,rfl⟩
  have v : A 1 e ∈ parents A (A 0 f) := mem_row.mpr ⟨f,rfl,d.symm⟩
  rcases le_total (parents A (A 0 e)).card (parents A (A 0 f)).card with t|t
  · exact ⟨_,_,r,card_pos.mpr ⟨_,mem_inter.mpr ⟨u,v⟩⟩,t⟩
  exact ⟨_,_,r.symm,card_pos.mpr ⟨_,mem_inter.mpr ⟨v,u⟩⟩,t⟩

theorem overlap_sufficient (h : (core A).card ≤ 2) (w : 0 < δ)
    (l : δ < 1) (c : 1 ≤ K) (g : overlapPairs A δ K) :
    Universal A (overlapPrice δ K) := by
  intro V _ p R hp
  by_cases v : WithoutFork A
  · exact enlarge (unit_law v p R hp) (le_max_left _ _)
  obtain ⟨i,j,r,u,d⟩ := overlap_find v
  exact reattach hp (overlap_upper (overlap_crop_rows r u h d) w l c (g i j r u d) p R hp)

/-- Sharp family criterion. All degrees, including the overlap itself, may grow. -/
theorem overlap_iff (F : Family)
    (h : ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → (core A).card ≤ 2) :
    UniformFamily F ↔ ∃ δ K : ℝ, 0 < δ ∧ δ < 1 ∧ 1 ≤ K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
        F A → overlapPairs A δ K := by
  constructor
  · rintro ⟨C,g⟩
    obtain ⟨n,l,_,s⟩ := overlap_margin C
    refine ⟨_,_,n,by linarith only [l],s,?_⟩
    intro I E _ _ A a i j _ u _
    exact overlap_necessary (g A a) u
  rintro ⟨δ,K,w,l,c,g⟩
  refine ⟨overlapPrice δ K,?_⟩
  intro I E _ _ A a
  exact overlap_sufficient (h A a) w l c (g A a)

end FormalResearch.Discrete.Paths.Fan
