import FormalResearch.Discrete.FanBridgeLower

/-!
# One extra incidence joins two unit-price components
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}

/-- A singleton row a and a row b containing the same site and at least one more. -/
structure Brush (A : Pattern 2 I E) (U : Finset I) (i a b : I) : Prop where
  base : i ∈ U
  distinct : a ≠ b
  size : 2 ≤ U.card
  rows : ∀ j, parents A j = if j = a then {i} else if j = b then U else ∅

theorem brush_lower (r : Brush A U i a b) (h : Universal A C) :
    loss U.card ≤ C := by
  refine bridge_lower (A:=A) (a:=a) (i:=i) (by simp [r.rows]) ?_ r.size h
  intro x hx
  have g : parents A b = U := by simp [r.rows,r.distinct.symm]
  exact Relation.ReflTransGen.single ⟨b,by rw [g]; exact r.base,by rwa [g]⟩

theorem brush_children (r : Brush A U i a b) (x : I) :
    children A x = if x = i then {a,b} else if x ∈ U then {b} else ∅ := by
  ext j
  rw [child_iff,r.rows]
  by_cases q : x = i
  · subst x
    by_cases h : j = a <;> by_cases w : j = b <;> simp [h,w,r.base,r.distinct,r.distinct.symm]
  by_cases h : j = a <;> by_cases w : j = b <;> by_cases t : x ∈ U <;> simp [q,h,t,w,r.distinct,r.distinct.symm]

theorem brush_shape (r : Brush A U i a b) :
    forks A = {i} ∧ core A = {a,b} ∧ incidences A = 2 := by
  have f : forks A = {i} := by
    ext x
    rw [forks,mem_filter,brush_children r]
    by_cases h : x = i <;> by_cases t : x ∈ U <;> simp [h,t,r.distinct]
  simp [f,core,incidences,brush_children r,r.distinct]

abbrev BrushSite (m : ℕ) := Fin (m+2)

def joinedBrush (m : ℕ) : Pattern 2 (BrushSite m) (Option (BrushSite m)) :=
  sides (fun e => e.getD 0) (fun e => if e.isSome then 1 else 0)

/-- Delete just the incidence from 0 to the large row 1. -/
def separateBrush (m : ℕ) :
    Pattern 2 (BrushSite m) {e : Option (BrushSite m) // e ≠ some 0} :=
  fun j e => joinedBrush m j e.val

theorem joined_brush (m : ℕ) : Brush (joinedBrush m) univ 0 0 1 := by
  refine ⟨mem_univ _,by simp,by simp [BrushSite],?_⟩
  intro j
  ext x
  rw [mem_row]
  by_cases h : j = 0
  · subst j
    rw [if_pos rfl,mem_singleton]
    constructor
    · rintro ⟨_|e,u,v⟩
      · exact v.symm
      simp [joinedBrush,sides] at u
    rintro rfl
    exact ⟨none,rfl,rfl⟩
  rw [if_neg h]
  by_cases t : j = 1
  · subst j
    rw [if_pos rfl]
    exact ⟨fun _ => mem_univ _,fun _ => ⟨some x,rfl,rfl⟩⟩
  rw [if_neg t]
  constructor
  · rintro ⟨_|e,u,_⟩
    · exact (h u.symm).elim
    exact (t u.symm).elim
  exact fun v => (notMem_empty _ v).elim

theorem separated_unit (m : ℕ) : Universal (separateBrush m) 1 := by
  intro V _ p R hp
  apply unit_law _ p R hp
  rintro ⟨_|e,u⟩ ⟨_|f,v⟩ w
  · rfl
  · exact (v (congrArg some w.symm)).elim
  · exact (u (congrArg some w)).elim
  rfl

theorem singleton_obstruction (C : ℝ) :
    ∀ᶠ m in atTop, Universal (separateBrush m) 1 ∧
      (forks (joinedBrush m)).card = 1 ∧ (core (joinedBrush m)).card = 2 ∧
      incidences (joinedBrush m) = 2 ∧ ¬ Universal (joinedBrush m) C := by
  have t := growth_unbounded.comp (tendsto_add_atTop_nat 2)
  filter_upwards [t.eventually (eventually_gt_atTop C)] with m h
  obtain ⟨f,c,d⟩ := brush_shape (joined_brush m)
  refine ⟨separated_unit _,by simp [f],by simp [c],d,fun z => ?_⟩
  have q := brush_lower (joined_brush m) z
  rw [card_univ,Fintype.card_fin] at q
  exact h.not_ge q

end FormalResearch.Discrete.Paths.Fan
