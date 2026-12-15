import FormalResearch.Discrete.FanCore

/-!
# Packing a positive fraction of all forks

Select just two witnesses per fork, then take a maximal disjoint
family. Each retained pair blocks at most twice the later degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

theorem two_tips (A : Pattern 2 I E) (i : ↥(forks A)) :
    ∃ f : Bool → I, Function.Injective f ∧ ∀ b, f b ∈ children A i := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (mem_filter.mp i.property).2
  refine ⟨fun b => if b then x else y,?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> simp_all [Ne.symm ne]
  · intro b
    cases b
    · exact hy
    · exact hx

def pairAt (A : Pattern 2 I E) (i : ↥(forks A)) := (two_tips A i).choose
def pairSet (A : Pattern 2 I E) (i : ↥(forks A)) := univ.image (pairAt A i)

theorem pair_inside (A : Pattern 2 I E) (i : ↥(forks A)) {y : I}
    (hy : y ∈ pairSet A i) : i.val ∈ parents A y := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact (child_iff _ _ _).mp ((two_tips A i).choose_spec.2 b)

theorem pair_mem (A : Pattern 2 I E) (i : ↥(forks A)) (b : Bool) :
    pairAt A i b ∈ pairSet A i := mem_image_of_mem _ (mem_univ _)

theorem maximal_pairs (A : Pattern 2 I E) :
    ∃ S : Finset ↥(forks A), (↑S : Set _).PairwiseDisjoint (pairSet A) ∧
      forks A ⊆ (S.biUnion (pairSet A)).biUnion (parents A) := by
  let F := (univ : Finset ↥(forks A)).powerset.filter fun S : Finset ↥(forks A) =>
    (↑S : Set _).PairwiseDisjoint (pairSet A)
  have f : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp
  obtain ⟨S,h,m⟩ := exists_max_image F card f
  have d := (mem_filter.mp h).2
  refine ⟨S,d,?_⟩
  intro i hi
  let x : ↥(forks A) := ⟨i,hi⟩
  have g : ∃ j ∈ S, ¬Disjoint (pairSet A x) (pairSet A j) := by
    by_contra! h
    have ne : x ∉ S := fun hx => disjoint_left.mp (h x hx) (pair_mem _ _ true) (pair_mem _ _ true)
    have w : insert x S ∈ F := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (subset_univ _),?_⟩
      rw [coe_insert]
      exact d.insert_of_notMem ne h
    have z := m _ w
    rw [card_insert_of_notMem ne] at z
    omega
  obtain ⟨j,hj,b⟩ := g
  obtain ⟨y,a,c⟩ := not_disjoint_iff.mp b
  exact mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨j,hj,c⟩,pair_inside A x a⟩

theorem many_pairs (A : Pattern 2 I E) (h : ∀ i, (parents A i).card ≤ k) :
    ∃ t, Nonempty (Packing A t k) ∧ (forks A).card ≤ t * (2*k) := by
  obtain ⟨S,d,g⟩ := maximal_pairs A
  let e := S.equivFin.symm
  let f (i : Fin S.card) := (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have tip_inj : Function.Injective (fun z : Fin S.card × Bool => pairAt A (f z.1) z.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ v
    change pairAt A (f i) a = pairAt A (f j) b at v
    have w : f i = f j := by
      by_contra ne
      exact disjoint_left.mp (d (e i).property (e j).property ne)
        (pair_mem A (f i) a) (v.symm ▸ pair_mem A (f j) b)
    obtain rfl := inj w
    exact Prod.ext rfl ((two_tips A (f i)).choose_spec.1 v)
  refine ⟨S.card,⟨⟨fun i => (f i).val,fun z => pairAt A (f z.1) z.2,
    Subtype.val_injective.comp inj,tip_inj,?_,?_,?_⟩⟩,?_⟩
  · intro i b
    obtain ⟨a,u,v⟩ := mem_row.mp (pair_inside A (f i) (pair_mem _ _ b))
    exact ⟨a,v,u⟩
  · intro i
    exact active_price (pair_inside A (f i) (pair_mem _ _ true))
  · intro i
    rw [later_price]
    exact h _
  · have c : (S.biUnion (pairSet A)).card ≤ S.card*2 := by
      refine card_biUnion_le_card_mul _ _ _ (fun i _ => ?_)
      exact card_image_le.trans (by simp)
    rw [← Nat.mul_assoc]
    exact ((card_le_card g).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => h i))).trans
      (Nat.mul_le_mul_right k c)

end FormalResearch.Discrete.Paths.Fan
