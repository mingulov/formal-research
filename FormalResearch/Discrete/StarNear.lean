import FormalResearch.Discrete.StarSealed

/-!
# Local injectivity instead of global distinctness

Only a pair of different roles in one window must identify its
physical occurrences. Remote singleton repetitions do no harm.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable [NeZero l] {u : Fin l → Role k → J} {a b : Role k}

def cutAt (loc : Role k ≃ Fin r) (d : ℕ) (i : Fin l) (a : Role k) :=
  if (loc a).val < d then i+1 else i

def LocallyClean (u : Fin l → Role k → J) :=
  ∀ (a b : Role k), a ≠ b → ∀ i j t v : Fin l, ∀ p q : Fin l,
    (i=p ∨ i=p+1) → (j=p ∨ j=p+1) → (t=q ∨ t=q+1) → (v=q ∨ v=q+1) →
    (u i a,u j b) = (u t a,u v b) → i=t ∧ j=v

theorem near_of_zero (loc : Role k ≃ Fin r) {x : Spot l r → J} (hc : faults J x = 0) :
    LocallyClean (byRole loc (rows x)) := by
  intro a b hab i j t v p q hi hj ht hv eq
  have localize (i j p : Fin l) (hi : i=p ∨ i=p+1) (hj : j=p ∨ j=p+1) :
      ((i,loc a),(j,loc b)) ∈ localPairs l r := by
    refine mem_filter.mpr ⟨mem_univ _,loc.injective.ne hab,?_⟩
    rcases hi with h|h <;> rcases hj with w|w <;> simp [nearby,h,w]
  by_contra he
  have inS : ((i,loc a),(j,loc b)) ∈ spoiled (localPairs l r) x := by
    refine mem_filter.mpr ⟨localize _ _ _ hi hj,_,localize _ _ _ ht hv,?_,eq⟩
    exact fun e => he ⟨congrArg (fun z => z.1.1) e,congrArg (fun z => z.2.1) e⟩
  exact Nat.ne_of_gt (card_pos.mpr ⟨_,inS⟩) hc

theorem line_near (f : Frame k d e) (j : Fin d) (hu : LocallyClean u) :
    LocallyClean (line f j u) := fun _ _ h => hu _ _ ((arm f j).injective.ne h)

theorem cut_near (loc : Role k ≃ Fin r) (d : ℕ) (i : Fin l) (a : Role k) :
    cutAt loc d i a = i ∨ cutAt loc d i a = i+1 := by
  unfold cutAt; split <;> simp

theorem cut_eq (loc : Role k ≃ Fin r) (hu : LocallyClean u) (h : a ≠ b)
    {i j : Fin l} {d t : ℕ}
    (eq : (seen loc u d i a,seen loc u d i b) = (seen loc u t j a,seen loc u t j b)) :
    cutAt loc d i a = cutAt loc t j a ∧ cutAt loc d i b = cutAt loc t j b := by
  apply hu a b h _ _ _ _ i j (cut_near _ _ _ _) (cut_near _ _ _ _)
    (cut_near _ _ _ _) (cut_near _ _ _ _)
  have read (d : ℕ) (i : Fin l) (a : Role k) :
      u (cutAt loc d i a) a = seen loc u d i a := by
    unfold cutAt seen; split <;> rfl
  simpa only [read] using eq

theorem near_pair_onto (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : LocallyClean u) (h : a ≠ b) : Function.Surjective (pairDiff loc u a b) := by
  intro v
  let key (d : ℕ) (i : Fin l) := (seen loc u d i a,seen loc u d i b)
  let t := (loc a).val
  let table : PairTable J := fun z => if z = key (t+1) 0 then v else 0
  have after (i : Fin l) :
      readPair loc u a b table (t+1) i = if i = 0 then v else 0 := by
    by_cases e : i = 0
    · simp [readPair,table,key,e]
    rw [if_neg e]
    apply if_neg
    intro eq
    have d := (cut_eq loc hu h eq).1
    simp [cutAt,t] at d
    contradiction
  have before (i : Fin l) : readPair loc u a b table t i = 0 := by
    apply if_neg
    intro e
    obtain ⟨x,y⟩ := cut_eq loc hu h e
    have ne := pos_ne loc h
    simp only [cutAt,t,lt_irrefl,↓reduceIte,Nat.lt_succ_self] at x y
    have c : i = 0 := by
      by_cases w : (loc b).val < (loc a).val
      · rw [if_pos w,if_pos (by omega)] at y; exact add_right_cancel y
      rwa [if_neg w,if_neg (by omega)] at y
    exact next_ne hl 0 (x.symm.trans c)
  exact ⟨table,by simp [pairDiff,stepDiff,after,before,t]⟩

theorem near_trigger_distinct (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : LocallyClean u) : Function.Injective (triggerKey loc u) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have eq (z : Fin 3) : seen loc u (loc (core a)).val i (core z) =
      seen loc u (loc (core b)).val j (core z) := by
    fin_cases z
    · exact congrArg Prod.fst h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2) h
  have same (z : Fin 3) : cutAt loc (loc (core a)).val i (core z) =
      cutAt loc (loc (core b)).val j (core z) := by
    obtain ⟨w,hw⟩ := exists_ne z
    exact (cut_eq loc hu (by simpa [core] using hw.symm) (Prod.ext (eq z) (eq w))).1
  have x := same a
  have y := same b
  simp only [cutAt,lt_irrefl,↓reduceIte] at x y
  rcases lt_trichotomy (loc (core a)).val (loc (core b)).val with t|t|t
  · rw [if_pos t] at x
    rw [if_neg t.not_gt] at y
    exact False.elim (next_ne hl j (x.symm.trans y))
  · rw [if_neg (not_lt.mpr t.ge)] at x
    exact Prod.ext (Sum.inl.inj (loc.injective (Fin.ext t))) x
  rw [if_neg t.not_gt] at x
  rw [if_pos t] at y
  exact False.elim (next_ne hl i (y.trans x.symm))

end FormalResearch.Discrete.Tight.Star
