import FormalResearch.Discrete.ClockResidues
import FormalResearch.Discrete.ClockLaw
import FormalResearch.Discrete.TightCycle
import Mathlib.Tactic.Abel

/-!
# Role-indexed pair masks

Within each role we require distinct IDs, not globally distinct ones.
The table difference seen at one endpoint of a pair is uniform and
appears with opposite sign at the other endpoint. This calculation
holds for every permutation of the roles around a block.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Role (k : ℕ) := Fin 3 ⊕ Fin k
abbrev core {k : ℕ} (a : Fin 3) : Role k := Sum.inl a
abbrev extra {k : ℕ} (e : Fin k) : Role k := Sum.inr e
abbrev Duo := Trice × Trice
abbrev PairTable (J : Type) := J × J → Trice
abbrev TripleTable (J : Type) := J × J × J → Trice

variable {k r l : ℕ} [NeZero l] {J : Type}
variable {loc : Role k ≃ Fin r} {u : Fin l → Role k → J} {a b c : Role k}

def GoodIDs (u : Fin l → Role k → J) := ∀ a, Function.Injective (fun i => u i a)

def seen (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (h : ℕ)
    (i : Fin l) (a : Role k) := if (loc a).val < h then u (i+1) a else u i a

def readPair (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (a b : Role k)
    (M : PairTable J) (h : ℕ) (i : Fin l) :=
  M (seen loc u h i a,seen loc u h i b)

def stepDiff (loc : Role k ≃ Fin r) (a : Role k) (v : ℕ → Fin l → Trice) :=
  (∑ i, v ((loc a).val+1) i) - ∑ i, v (loc a).val i

def pairDiff (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (a b : Role k)
    (M : PairTable J) := stepDiff loc a (readPair loc u a b M)

omit [NeZero l] in
theorem stepDiff_add (loc : Role k ≃ Fin r) (a : Role k) (v w : ℕ → Fin l → Trice) :
    stepDiff loc a (v+w) = stepDiff loc a v + stepDiff loc a w := by
  simp only [stepDiff,Pi.add_apply,sum_add_distrib]
  abel

omit [NeZero l] in
theorem stepDiff_sub (loc : Role k ≃ Fin r) (a : Role k) (v w : ℕ → Fin l → Trice) :
    stepDiff loc a (v-w) = stepDiff loc a v - stepDiff loc a w := by
  simp only [stepDiff,Pi.sub_apply,sum_sub_distrib]
  abel

omit [NeZero l] in
theorem stepDiff_sum {ι : Type} [Fintype ι] (loc : Role k ≃ Fin r) (a : Role k)
    (v : ι → ℕ → Fin l → Trice) :
    stepDiff loc a (∑ j, v j) = ∑ j, stepDiff loc a (v j) := by
  simp only [stepDiff,Finset.sum_apply,← sum_sub_distrib]
  rw [sum_comm]

theorem pairDiff_add (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a b : Role k) (M N : PairTable J) :
    pairDiff loc u a b (M+N) = pairDiff loc u a b M + pairDiff loc u a b N :=
  stepDiff_add _ _ _ _

omit [NeZero l] in
theorem pos_ne (loc : Role k ≃ Fin r) (h : a ≠ b) : (loc a).val ≠ (loc b).val :=
  fun e => h (loc.injective (Fin.ext e))

theorem seen_other (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (h : a ≠ b) (i : Fin l) :
    seen loc u ((loc a).val+1) i b = seen loc u (loc a).val i b := by
  have t := pos_ne loc h
  simp only [seen,show (loc b).val < (loc a).val + 1 ↔ (loc b).val < (loc a).val by omega]

theorem pair_other (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (h : c ≠ a) (g : c ≠ b) (M : PairTable J) :
    stepDiff loc c (readPair loc u a b M) = 0 := by
  simp only [stepDiff,readPair,seen_other loc u h,seen_other loc u g,sub_self]

theorem pair_opposite (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (h : a ≠ b) (M : PairTable J) :
    stepDiff loc b (readPair loc u a b M) = -pairDiff loc u a b M := by
  have rotate : (∑ i, M (u (i+1) a,u (i+1) b)) = ∑ i, M (u i a,u i b) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => M (u i a,u i b))
  have ne := pos_ne loc h
  rcases ne.lt_or_gt with t|t
  · simp only [pairDiff,stepDiff,readPair,seen,
      show (loc a).val < (loc b).val + 1 by omega,t,
      show ¬ (loc b).val < (loc a).val + 1 by omega,not_lt.mpr t.le,
      Nat.lt_succ_self,lt_irrefl,↓reduceIte,rotate,neg_sub]
  · simp only [pairDiff,stepDiff,readPair,seen,
      show (loc b).val < (loc a).val + 1 by omega,t,
      show ¬ (loc a).val < (loc b).val + 1 by omega,not_lt.mpr t.le,
      Nat.lt_succ_self,lt_irrefl,↓reduceIte,rotate,neg_sub]

theorem next_ne (hl : 2 ≤ l) (i : Fin l) : i+1 ≠ i := by
  intro e
  have h : (1:Fin l) = 0 := add_left_cancel (show i+1 = i+0 by simpa using e)
  have f := congrArg Fin.val h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Fin.val_one,Fin.val_zero] at f
  omega

theorem pairDiff_onto (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : GoodIDs u) (h : a ≠ b) : Function.Surjective (pairDiff loc u a b) := by
  intro v
  let f : Fin l → J := fun i => seen loc u (loc a).val i b
  have inj : Function.Injective f := by
    intro x y he
    unfold f seen at he
    split at he
    · exact add_right_cancel (hu b he)
    exact hu b he
  let table : PairTable J := fun z => if z = (u (0+1) a,f 0) then v else 0
  have after (i : Fin l) :
      readPair loc u a b table ((loc a).val+1) i = if i = 0 then v else 0 := by
    rw [readPair,seen_other loc u h]
    by_cases e : i = 0
    · simp [table,seen,f,e]
    have n : f i ≠ f 0 := fun t => e (inj t)
    simp only [table,Prod.mk.injEq,if_neg e]
    exact if_neg (fun t => n t.2)
  have before (i : Fin l) : readPair loc u a b table (loc a).val i = 0 := by
    apply if_neg
    intro e
    have d : i = 0 := inj (congrArg Prod.snd e)
    have t : u i a = u (0+1) a := by
      simpa only [seen,lt_irrefl,↓reduceIte] using congrArg Prod.fst e
    exact next_ne hl 0 ((hu a t).symm.trans d)
  exact ⟨table,by simp [pairDiff,stepDiff,after,before]⟩

end FormalResearch.Discrete.Tight
