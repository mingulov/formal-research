import FormalResearch.Discrete.FanBandClass

/-!
# A geometric progression of widths refutes the unrestricted row criterion
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

abbrev BandSite (n : ℕ) := Σ i : Fin n, Fin (2^i.val) × Bool

variable {n : ℕ}

def bandTooth (i : Fin n) (b : Bool) : BandSite n := ⟨i,⟨0,by positivity⟩,b⟩

def bandComb (n : ℕ) : Pattern 2 (BandSite n) (BandSite n × Bool) :=
  sides Prod.fst (fun e => bandTooth e.1.1 e.2)

def bandFibre (i : Fin n) : Finset (BandSite n) := univ.filter (fun x => x.1 = i)

theorem band_fibre_card (i : Fin n) : (bandFibre i).card = 2^i.val*2 := by
  let f : (Fin (2^i.val) × Bool) ↪ BandSite n := Function.Embedding.sigmaMk (β:=fun j : Fin n => Fin (2^j.val) × Bool) i
  have h : bandFibre i = univ.map f := by
    ext x
    rw [bandFibre,mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨_,e⟩
      rcases x with ⟨j,x⟩
      change j = i at e
      subst j
      exact ⟨x,mem_univ _,rfl⟩
    rintro ⟨y,_,rfl⟩
    exact ⟨mem_univ _,rfl⟩
  rw [h,card_map,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]

theorem band_parents (i : Fin n) (b : Bool) :
    parents (bandComb n) (bandTooth i b) = bandFibre i := by
  ext x
  rw [mem_row,bandFibre,mem_filter]
  constructor
  · rintro ⟨⟨x,t⟩,u,rfl⟩
    exact ⟨mem_univ _,congrArg Sigma.fst u⟩
  rintro ⟨_,h⟩
  exact ⟨(x,b),congrArg (fun j => bandTooth j b) h,rfl⟩

theorem band_children (x : BandSite n) :
    children (bandComb n) x = univ.image (bandTooth x.1) := by
  ext y
  rw [child_iff,mem_row,mem_image]
  constructor
  · rintro ⟨⟨z,b⟩,e,rfl⟩
    exact ⟨b,mem_univ _,e⟩
  rintro ⟨b,_,rfl⟩
  exact ⟨(x,b),rfl,rfl⟩

theorem band_branches (x : BandSite n) : (children (bandComb n) x).card = 2 := by
  have f : Function.Injective (bandTooth x.1) := by
    intro a b e
    exact congrArg (fun u : BandSite n => u.2.2) e
  rw [band_children,card_image_of_injective _ f,card_univ,Fintype.card_bool]

theorem band_separate (n : ℕ) : parallelRows (bandComb n) := by
  intro j k
  by_cases h : Disjoint (parents (bandComb n) j) (parents (bandComb n) k)
  · exact Or.inr h
  obtain ⟨x,u,v⟩ := not_disjoint_iff.mp h
  rw [← child_iff,band_children] at u v
  obtain ⟨b,_,rfl⟩ := mem_image.mp u
  obtain ⟨c,_,rfl⟩ := mem_image.mp v
  left
  rw [band_parents,band_parents]

theorem band_shape {U : Finset (BandSite n)} (h : U ∈ sheetSets (bandComb n)) :
    ∃ i : Fin n, U = bandFibre i := by
  obtain ⟨⟨x,hx⟩,j,hj⟩ := (mem_filter.mp (mem_filter.mp h).1).2
  have e := (rowGroup_eq _ _ _).mp hj
  rw [← e,← child_iff,band_children] at hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact ⟨x.1,e.symm.trans (band_parents _ _)⟩

theorem band_order {i j : Fin n}
    (h : sheetSize (bandFibre i) < 2*sheetSize (bandFibre j)) : i ≤ j := by
  unfold sheetSize at h
  rw [band_fibre_card,band_fibre_card] at h
  have t : 2^i.val*2 < 2*(2^j.val*2) := by exact_mod_cast h
  by_contra! a
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show j.val+1 ≤ i.val from a)
  rw [pow_succ] at z
  omega

theorem band_comb_load (n : ℕ) : bandLimit (sheetSets (bandComb n)) sheetSize 1 := by
  intro S s a
  apply card_le_one_iff.mpr
  intro U V hu hv
  have l := a U hu V hv
  have r := a V hv U hu
  obtain ⟨i,rfl⟩ := band_shape (s hu)
  obtain ⟨j,rfl⟩ := band_shape (s hv)
  exact congrArg bandFibre (le_antisymm (band_order l) (band_order r))

theorem band_comb_core (n : ℕ) : (core (bandComb n)).card = n*2 := by
  let f : Fin n × Bool → BandSite n := fun x => bandTooth x.1 x.2
  have a : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : BandSite n => z.2.2) h)
  have e : core (bandComb n) = univ.image f := by
    ext j
    rw [core,mem_biUnion,mem_image]
    constructor
    · rintro ⟨x,_,v⟩
      rw [band_children] at v
      obtain ⟨b,_,rfl⟩ := mem_image.mp v
      exact ⟨(x.1,b),mem_univ _,rfl⟩
    rintro ⟨⟨i,b⟩,_,rfl⟩
    exact ⟨bandTooth i b,mem_filter.mpr ⟨mem_univ _,by rw [band_branches]; decide⟩,
      by rw [band_children]; exact mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
  rw [e,card_image_of_injective _ a,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]

end FormalResearch.Discrete.Paths.Fan
