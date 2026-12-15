import FormalResearch.Discrete.FanGlue

/-!
# Only branching earlier vertices need to be charged

Keep exactly those later rows that meet a branching earlier slot.
All discarded rows form a separate unit-price pattern.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def crop (A : Pattern 2 I E) (s : Finset I) : Pattern 2 I {e // A 0 e ∈ s} :=
  fun j e => A j e.val

def forks (A : Pattern 2 I E) := univ.filter (fun i => 1 < (children A i).card)
def core (A : Pattern 2 I E) := (forks A).biUnion (children A)
def region (A : Pattern 2 I E) := sides ((core A).biUnion (parents A)) (core A)

variable {A : Pattern 2 I E}

omit [DecidableEq I] in
theorem parents_crop (A : Pattern 2 I E) (s : Finset I) (j : I) :
    parents (crop A s) j ⊆ parents A j := by
  intro i hi
  obtain ⟨e,a,b⟩ := mem_row.mp hi
  exact mem_row.mpr ⟨e.val,a,b⟩

theorem bounded_crop (h : Bounded A k) (s : Finset I) : Bounded (crop A s) k := by
  refine ⟨fun j => (card_le_card (parents_crop _ _ _)).trans (h.1 _),?_⟩
  intro i
  exact (card_le_card (show children (crop A s) i ⊆ children A i from
    fun j hj => (child_iff _ _ _).mpr (parents_crop A s j ((child_iff _ _ _).mp hj)))).trans (h.2 _)

omit [DecidableEq I] in
theorem prices_crop (A : Pattern 2 I E) (s : Finset I) (j : Fin 2) (i : I) :
    paths (crop A s) j i ≤ paths A j i := by
  fin_cases j
  · change paths (crop A s) 0 i ≤ paths A 0 i
    rw [later_price,later_price]
    exact card_le_card (parents_crop A s i)
  · change paths (crop A s) 1 i ≤ paths A 1 i
    rw [earlier_price,earlier_price]
    split
    · rename_i h
      obtain ⟨e,he⟩ := h
      rw [if_pos ⟨e.val,he⟩]
    · exact Nat.zero_le _

theorem edge_child (A : Pattern 2 I E) (e : E) : A 0 e ∈ children A (A 1 e) :=
  (child_iff _ _ _).mpr (mem_row.mpr ⟨e,rfl,rfl⟩)

theorem region_iff (A : Pattern 2 I E) (e : E) (j : Fin 2) :
    A j e ∈ region A j ↔ A 0 e ∈ core A := by
  fin_cases j
  · rfl
  change A 1 e ∈ (core A).biUnion (parents A) ↔ _
  constructor
  · intro h
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp h
    by_cases v : A 0 e = y
    · rwa [v]
    have w := one_lt_card.mpr ⟨_,edge_child A e,y,(child_iff _ _ _).mpr hx,v⟩
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,w⟩,edge_child A e⟩
  · intro h
    exact mem_biUnion.mpr ⟨_,h,mem_row.mpr ⟨e,rfl,rfl⟩⟩

theorem fringe (A : Pattern 2 I E) : WithoutFork (crop A (core A)ᶜ) := by
  intro e f he
  change A 1 e.val = A 1 f.val at he
  change A 0 e.val = A 0 f.val
  by_contra v
  have b : A 0 f.val ∈ children A (A 1 e.val) := he.symm ▸ edge_child A f.val
  have w := one_lt_card.mpr ⟨_,edge_child A e.val,_,b,v⟩
  exact (mem_compl.mp e.property)
    (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,w⟩,edge_child A e.val⟩)

theorem reattach {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {C : ℝ}
    (hp : 0 < Paths.density p R) (h : Atomic (crop A (core A)) p R C) :
    Atomic A p R C := by
  obtain ⟨μ,a,b⟩ := unit_law (fringe A) p R hp
  obtain ⟨ν,c,d⟩ := h
  refine ⟨glue (region A) μ ν,?_,fun T z => glue_cap p T (region A) z (prices_crop _ _)
    (prices_crop _ _) hp (Law.mass_one _ _) (b _ _) (d _ _)⟩
  intro z hz
  obtain ⟨⟨x,y⟩,g,rfl⟩ := (μ.independent ν).preimage_pos
    (fun z => cut (region A) z.1 z.2) z hz
  obtain ⟨hx,hy⟩ := (strict_mul (μ.nn x) (ν.nn y)).mp g
  intro e
  by_cases v : A 0 e ∈ core A
  · have eq : (fun j => cut (region A) x y j (A j e)) = (fun j => y j (A j e)) :=
      funext fun j => if_pos ((region_iff A e j).mpr v)
    rw [eq]
    exact c y hy ⟨e,v⟩
  · have eq : (fun j => cut (region A) x y j (A j e)) = (fun j => x j (A j e)) :=
      funext fun j => if_neg (mt (region_iff A e j).mp v)
    rw [eq]
    exact a x hx ⟨e,mem_compl.mpr v⟩

theorem fork_upper (h : Bounded A k) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R) :
    Atomic A p R (UnitPrice k ^ ((forks A).card * k)) := by
  apply reattach hp
  apply enlarge (degree_upper (bounded_crop h _) hp)
  apply pow_le_pow_right₀ (unit_ge _)
  have g : targets (parents (crop A (core A))) ⊆ core A := by
    intro j hj
    obtain ⟨x,hx⟩ := (mem_filter.mp hj).2
    obtain ⟨e,rfl,_⟩ := mem_row.mp hx
    exact e.property
  exact (card_le_card g).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => h.2 j))

end FormalResearch.Discrete.Paths.Fan
