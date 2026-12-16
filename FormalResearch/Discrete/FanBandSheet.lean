import FormalResearch.Discrete.FanBandPrice

/-!
# Parallel rows and their distinct parent sets
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

/-- Parent sets of different rows coincide or are disjoint. -/
def parallelRows (A : Pattern 2 I E) :=
  ∀ j k, parents A j = parents A k ∨ Disjoint (parents A j) (parents A k)

def rowGroup (A : Pattern 2 I E) (U : Finset I) :=
  univ.filter fun j => parents A j = U

def sheetAll (A : Pattern 2 I E) :=
  univ.filter fun U : Finset I => U.Nonempty ∧ (rowGroup A U).Nonempty

/-- Only the repeated, nonempty sets of parents carry a cost. -/
def sheetSets (A : Pattern 2 I E) :=
  (sheetAll A).filter fun U => 2 ≤ (rowGroup A U).card

def sheetSize (U : Finset I) : ℝ := U.card

def sheetScope (A : Pattern 2 I E) (U : Finset I) := sides U (rowGroup A U)

theorem rowGroup_eq (A : Pattern 2 I E) (j : I) (U : Finset I) :
    j ∈ rowGroup A U ↔ parents A j = U := by simp [rowGroup]

theorem sheet_active (A : Pattern 2 I E) (e : E) :
    parents A (A 0 e) ∈ sheetAll A := by
  refine mem_filter.mpr ⟨mem_univ _,⟨A 1 e,mem_row.mpr ⟨e,rfl,rfl⟩⟩,?_⟩
  exact ⟨A 0 e,(rowGroup_eq _ _ _).mpr rfl⟩

theorem sheet_rect (h : U ∈ sheetAll A) :
    Rectangle (crop A (rowGroup A U)) U (rowGroup A U) := by
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  refine ⟨a,b,?_⟩
  intro j
  split
  · rename_i v
    rw [← (rowGroup_eq A j U).mp v] -- the active parent set
    refine Subset.antisymm (parents_crop _ _ _) ?_
    intro z hz
    obtain ⟨e,k,u⟩ := mem_row.mp hz
    exact mem_row.mpr ⟨⟨e,k.symm ▸ (rowGroup_eq A j _).mpr rfl⟩,k,u⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨e,k,_⟩ := mem_row.mp ha
  change A 0 e.val = j at k
  exact (by assumption : j ∉ rowGroup A U) (k ▸ e.property)

theorem sheet_inside (g : parallelRows A) (h : U ∈ sheetAll A) (e : E) (t : Fin 2) :
    A t e ∈ sheetScope A U t ↔ parents A (A 0 e) = U := by
  fin_cases t
  · exact rowGroup_eq _ _ _
  change A 1 e ∈ U ↔ _
  have a : A 1 e ∈ parents A (A 0 e) := mem_row.mpr ⟨e,rfl,rfl⟩
  obtain ⟨j,hj⟩ := (mem_filter.mp h).2.2
  have eq := (rowGroup_eq A j U).mp hj
  refine ⟨fun v => ?_,fun v => v ▸ a⟩
  exact ((g _ j).resolve_right (not_disjoint_iff.mpr ⟨_,a,eq.symm ▸ v⟩)).trans eq

theorem sheet_bound (g : ∀ i, (children A i).card ≤ D) (h : U ∈ sheetAll A) :
    (rowGroup A U).card ≤ D := by
  obtain ⟨i,hi⟩ := (mem_filter.mp h).2.1
  refine (card_le_card ?_).trans (g i)
  intro j hj
  rw [child_iff,(rowGroup_eq A j U).mp hj]
  exact hi

theorem sheet_disjoint (g : parallelRows A) {W : Finset I}
    (u : U ∈ sheetAll A) (w : W ∈ sheetAll A) (n : U ≠ W) :
    Disjoint U W := by
  obtain ⟨i,hi⟩ := (mem_filter.mp u).2.2
  obtain ⟨j,hj⟩ := (mem_filter.mp w).2.2
  have h := g i j
  rw [(rowGroup_eq A i U).mp hi,(rowGroup_eq A j W).mp hj] at h
  exact h.resolve_left n

end FormalResearch.Discrete.Paths.Fan
