import FormalResearch.Discrete.StarRun

/-!
# Keeping all uncontaminated shadows

Each physical block and cut contributes all deleted positions except
the cut itself. A spoiled arc contaminates only two adjacent blocks.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


abbrev Stamp (l r : ℕ) := Fin l × Fin r × Fin r

def slots (l r : ℕ) : Finset (Stamp l r) := univ.filter (fun t => t.2.1 ≠ t.2.2)

theorem slots_card (l r : ℕ) : (slots l r).card = l*r*(r-1) := by
  have one (i : Fin r) : (∑ j : Fin r, if i ≠ j then 1 else 0 : ℕ) = r-1 := by
    have e : (univ.filter fun j => i ≠ j) = univ.erase i := by
      ext j
      simp [ne_comm]
    rw [sum_boole,e,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_id]
  have h := sum_boole (R:=ℕ) (fun t : Stamp l r => t.2.1 ≠ t.2.2) univ
  rw [Nat.cast_id] at h
  rw [slots,← h,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

variable [NeZero l]

def affected (e : Arc (Spot l r)) : Finset (Stamp l r) :=
  ({e.1.1,e.1.1-1}:Finset (Fin l)) ×ˢ univ

def kept (x : Spot l r → J) :=
  slots l r \ (spoiled (localPairs l r) x).biUnion affected

theorem kept_size (x : Spot l r → J) :
    l*r*(r-1) ≤ (kept x).card + 2*r*r*faults J x := by
  let R := (spoiled (localPairs l r) x).biUnion affected
  have bd (e : Arc (Spot l r)) : (affected e).card ≤ 2*(r*r) := by
    rw [affected,card_product,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by simp))
  have size : R.card ≤ faults J x * (2*(r*r)) := by
    exact card_biUnion_le.trans
      (((spoiled (localPairs l r) x).sum_le_card_nsmul (fun e => (affected e).card) _
        (fun e _ => bd e)).trans_eq (smul_eq_mul _ _))
  have sub : slots l r ⊆ kept x ∪ R := by
    intro a ha
    by_cases h : a ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  rw [← slots_card]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) (size.trans_eq (by ring))))

def viewed (t : Stamp l r) : Fin r → Spot l r := visible t.1 t.2.1.val

theorem protected_pair {x : Spot l r → J} {t : Stamp l r} (ht : t ∈ kept x)
    {a b : Fin r} (h : a ≠ b) {e : Arc (Spot l r)} (he : e ∈ localPairs l r)
    (eq : mark x (viewed t a,viewed t b) = mark x e) : (viewed t a,viewed t b) = e := by
  by_contra v
  have bad : (viewed t a,viewed t b) ∈ spoiled (localPairs l r) x :=
    mem_filter.mpr ⟨visible_pair _ _ _ _ h,e,he,v,eq⟩
  apply (mem_sdiff.mp ht).2
  refine mem_biUnion.mpr ⟨_,bad,mem_product.mpr ⟨?_,mem_univ _⟩⟩
  simp only [viewed,visible,mem_insert,mem_singleton]
  split <;> simp

end FormalResearch.Discrete.Tight.Star
