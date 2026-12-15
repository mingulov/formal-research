import FormalResearch.Discrete.StarSlots

/-!
# Injectivity of the retained charts

Each retained face has at least two columns. An ID pair identifies
those physical positions, and then the face determines its cut.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable [NeZero l] {x : Spot l r → J} {t v : Stamp l r}

def ticket (g : Role k ≃ Fin r) (x : Spot l r → J) (t : Stamp l r) :=
  paper ((x ∘ viewed t) ∘ g) (g.symm t.2.2)

theorem clean_columns {x : Spot l r → J} {t : Stamp l r} (h : t ∈ kept x) :
    Function.Injective (x ∘ viewed t) := by
  intro i j e
  by_contra v
  have g : (viewed t i,viewed t j) = (viewed t j,viewed t i) :=
    protected_pair h v (visible_pair _ _ _ _ (Ne.symm v)) (Prod.ext e e.symm)
  exact v (congrArg (fun z => z.1.2) g)

theorem ticket_covers (hr : 3 ≤ r) (g : Role k ≃ Fin r) (ht : t ∈ kept x)
    (same : ticket g x t = ticket g x v) (i : Fin r) (hi : i ≠ t.2.2) :
    i ≠ v.2.2 ∧ viewed t i = viewed v i := by
  have cover (a) (ha : a ≠ t.2.2) :
      ∃ b, b ≠ v.2.2 ∧ (x ∘ viewed v) b = (x ∘ viewed t) a := by
    rw [← paper_place _ g _ _,← show paper ((x ∘ viewed t) ∘ g) (g.symm t.2.2) =
      paper ((x ∘ viewed v) ∘ g) (g.symm v.2.2) from same]
    exact (paper_place _ _ _ _).mpr ⟨a,ha,rfl⟩
  have card : 0 < ((univ.erase i).erase t.2.2).card := by
    rw [card_erase_of_mem (by simp [Ne.symm hi]),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]; omega
  obtain ⟨j,hj⟩ := card_pos.mp card
  obtain ⟨nj,nj'⟩ := mem_erase.mp hj
  have ne := Ne.symm (mem_erase.mp nj').1
  obtain ⟨a,na,ea⟩ := cover i hi
  obtain ⟨b,_,eb⟩ := cover j nj
  have ab : a ≠ b := fun u => ne (clean_columns ht
    (ea.symm.trans ((congrArg (x ∘ viewed v) u).trans eb)))
  have eq := protected_pair ht ne (visible_pair v.1 v.2.1.val _ _ ab)
    (Prod.ext ea.symm eb.symm)
  have ia : i = a := congrArg (fun z => z.1.2) eq
  subst a
  exact ⟨na,congrArg Prod.fst eq⟩

theorem ticket_inj (hr : 3 ≤ r) (hl : 2 ≤ l) (g : Role k ≃ Fin r) (x : Spot l r → J) :
    Function.Injective (fun s : ↥(kept x) => ticket g x s.val) := by
  rintro ⟨⟨i,a,j⟩,ht⟩ ⟨⟨b,c,u⟩,hv⟩ eq
  have tj : a ≠ j := (mem_filter.mp (mem_sdiff.mp ht).1).2
  have vc : c ≠ u := (mem_filter.mp (mem_sdiff.mp hv).1).2
  have ju : j = u := by
    by_contra z
    exact (ticket_covers hr g ht eq u (Ne.symm z)).1 rfl
  subst u
  have e := congrArg Prod.fst (ticket_covers hr g ht eq a tj).2
  have f := congrArg Prod.fst (ticket_covers hr g ht eq c vc).2
  simp only [viewed,visible,lt_irrefl,↓reduceIte] at e f
  rcases lt_trichotomy a.val c.val with ac|ac|ac
  · rw [if_pos ac] at e
    rw [if_neg ac.not_gt] at f
    exact False.elim (next_ne hl b (e.symm.trans f))
  · have aeq := Fin.ext ac
    subst c
    clear f
    simp at e
    subst b
    rfl
  rw [if_neg ac.not_gt] at e
  rw [if_pos ac] at f
  exact False.elim (next_ne hl i (f.trans e.symm))

end FormalResearch.Discrete.Tight.Star
