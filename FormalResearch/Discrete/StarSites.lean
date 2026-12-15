import FormalResearch.Discrete.StarPairPrice

/-!
# A bounded-degree set of physical pairs

A pair is local if it uses different columns of the same or
adjacent blocks. Every ordered pair in a window is local.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


abbrev Spot (l r : ℕ) := Fin l × Fin r

variable [NeZero l]

def nearby (a : Spot l r) : Finset (Spot l r) :=
  ({a.1,a.1+1,a.1-1}:Finset (Fin l)) ×ˢ univ

def localPairs (l r : ℕ) [NeZero l] : Finset (Arc (Spot l r)) :=
  univ.filter (fun e => e.1.2 ≠ e.2.2 ∧ e.2 ∈ nearby e.1 ∧ e.1 ∈ nearby e.2)

def visible (i : Fin l) (d : ℕ) (j : Fin r) : Spot l r :=
  (if j.val < d then i+1 else i,j)

def rows (x : Spot l r → J) : Layout l r J := fun i j => x (i,j)

theorem visible_pair (i : Fin l) (d : ℕ) (a b : Fin r) (h : a ≠ b) :
    (visible i d a,visible i d b) ∈ localPairs l r := by
  refine mem_filter.mpr ⟨mem_univ _,h,?_,?_⟩ <;>
    by_cases g : a.val < d <;> by_cases k : b.val < d <;> simp [nearby,visible,g,k]

theorem visible_word (i : Fin l) (d : ℕ) (x : Spot l r → J) :
    mixedWord (rows x i) (rows x (i+1)) d = x ∘ visible i d := by
  funext j
  simp only [mixedWord,rows,Function.comp_apply,visible]
  split <;> rfl

theorem local_loop (e : Arc (Spot l r)) (h : e ∈ localPairs l r) : e.1 ≠ e.2 :=
  fun eq => (mem_filter.mp h).2.1 (congrArg Prod.snd eq)

theorem local_degree (i : Spot l r) : (incident (localPairs l r) i).card ≤ 6*r := by
  have n : (nearby i).card ≤ 3*r := by
    rw [nearby,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _))
  let a := (nearby i).image (fun j => (i,j))
  let b := (nearby i).image (fun j => (j,i))
  have sub : incident (localPairs l r) i ⊆ a ∪ b := by
    rintro ⟨u,v⟩ h
    obtain ⟨inE,hi⟩ := mem_filter.mp h
    obtain ⟨_,_,p,q⟩ := mem_filter.mp inE
    simp only [endpoints,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨v,p,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨u,q,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n)).trans_eq (by ring)))

theorem local_count (l r : ℕ) [NeZero l] : (localPairs l r).card ≤ l*r*(6*r) := by
  let E := localPairs l r
  have sub : E ⊆ univ.biUnion (incident E) := fun e he =>
    mem_biUnion.mpr ⟨e.1,mem_univ _,mem_filter.mpr ⟨he,by simp [endpoints]⟩⟩
  have b := (card_le_card sub).trans (card_biUnion_le.trans
    (univ.sum_le_card_nsmul (fun i => (incident E i).card) (6*r) (fun i _ => local_degree i)))
  simpa [Spot,E] using b

end FormalResearch.Discrete.Tight.Star
