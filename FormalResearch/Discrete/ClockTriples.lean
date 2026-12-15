import FormalResearch.Discrete.ClockPairs
import Mathlib.Tactic.FinCases

/-!
# Shared triggers

Select each special triple just before one of its three roles is
updated. There are exactly 3ℓ distinct entries. Regardless of the
relative order of the special roles, equality of the differences
at roles 0 and 1 forces their total to be zero modulo three.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r l : ℕ} [NeZero l] {J : Type} {loc : Role k ≃ Fin r}
variable {u : Fin l → Role k → J}

def triple (v : Role k → J) := (v (core 0),v (core 1),v (core 2))

def triggerKey (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (a : Fin 3 × Fin l) := triple (seen loc u (loc (core a.1)).val a.2)

def readTrigger (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (B : TripleTable J)
    (h : ℕ) (i : Fin l) := B (triple (seen loc u h i))

theorem trigger_distinct (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : GoodIDs u) : Function.Injective (triggerKey loc u) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have eq (z : Fin 3) : seen loc u (loc (core a)).val i (core z) =
      seen loc u (loc (core b)).val j (core z) := by
    fin_cases z
    · exact congrArg Prod.fst h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2) h
  have x := eq a
  have y := eq b
  simp only [seen,lt_irrefl,↓reduceIte] at x y
  rcases lt_trichotomy (loc (core a)).val (loc (core b)).val with t|t|t
  · rw [if_pos t] at x
    rw [if_neg t.not_gt] at y
    exact False.elim (next_ne hl j ((hu _ x).symm.trans (hu _ y)))
  · rw [if_neg (not_lt.mpr t.ge)] at x
    exact Prod.ext (Sum.inl.inj (loc.injective (Fin.ext t))) (hu _ x)
  rw [if_neg t.not_gt] at x
  rw [if_pos t] at y
  exact False.elim (next_ne hl i ((hu _ y).trans (hu _ x).symm))

theorem next_trigger (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (a b c : Fin 3) (cover : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    (cycle :
      ((loc (core a)).val < (loc (core b)).val ∧ (loc (core b)).val < (loc (core c)).val) ∨
      ((loc (core b)).val < (loc (core c)).val ∧ (loc (core c)).val < (loc (core a)).val) ∨
      ((loc (core c)).val < (loc (core a)).val ∧ (loc (core a)).val < (loc (core b)).val)) :
    (∑ i, readTrigger loc u B ((loc (core a)).val+1) i) =
      ∑ i, readTrigger loc u B (loc (core b)).val i := by
  by_cases f : (loc (core a)).val < (loc (core b)).val
  · have eq (d : Fin 3) (i : Fin l) :
        seen loc u ((loc (core a)).val+1) i (core d) =
          seen loc u (loc (core b)).val i (core d) := by
      have t : (loc (core d)).val < (loc (core a)).val+1 ↔
          (loc (core d)).val < (loc (core b)).val := by
        rcases cover d with rfl|rfl|rfl <;> omega
      simp only [seen,t]
    simp only [readTrigger,triple,eq]
  rw [← Equiv.sum_comp (Equiv.addRight 1)
    (readTrigger loc u B (loc (core b)).val)]
  apply sum_congr rfl
  intro i _
  have eq (d : Fin 3) :
      seen loc u ((loc (core a)).val+1) i (core d) =
        seen loc u (loc (core b)).val (i+1) (core d) := by
    unfold seen
    rw [if_pos,if_neg] <;> rcases cover d with rfl|rfl|rfl <;> omega
  change _ = readTrigger loc u B (loc (core b)).val (i+1)
  simp only [readTrigger,triple,eq]

theorem sum_triggers (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J)
    (h : stepDiff loc (core 0) (readTrigger loc u B) =
         stepDiff loc (core 1) (readTrigger loc u B)) :
    ∑ a, B (triggerKey loc u a) = 0 := by
  let v (a : Fin 3) := (loc (core a)).val
  have n01 : v 0 ≠ v 1 := pos_ne loc (by simp [core])
  have n02 : v 0 ≠ v 2 := pos_ne loc (by simp [core])
  have n12 : v 1 ≠ v 2 := pos_ne loc (by simp [core])
  let t (a : Fin 3) := ∑ i, readTrigger loc u B (v a) i
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    show (univ : Finset (Fin 0)) = ∅ by simp,Finset.sum_empty,add_zero]
  change t 0 + (t 1 + t 2) = 0
  unfold stepDiff at h
  have th (x : Trice) : x+(x+x) = 0 := by
    calc
      _ = (3:Trice)*x := by ring
      _ = 0 := by rw [show (3:Trice) = 0 by decide,zero_mul]
  by_cases ord : (v 0 < v 1 ∧ v 1 < v 2) ∨ (v 1 < v 2 ∧ v 2 < v 0) ∨ (v 2 < v 0 ∧ v 0 < v 1)
  · rw [next_trigger loc u B 0 1 2 (by decide) ord,
      next_trigger loc u B 1 2 0 (by decide) (by change
        (v 1 < v 2 ∧ v 2 < v 0) ∨ (v 2 < v 0 ∧ v 0 < v 1) ∨ (v 0 < v 1 ∧ v 1 < v 2); omega)] at h
    change t 1 - t 0 = t 2 - t 1 at h
    calc
      _ = t 1+(t 1+t 1) - ((t 1 - t 0) - (t 2 - t 1)) := by abel
      _ = 0 := by rw [h,sub_self,sub_zero,th]
  rw [next_trigger loc u B 0 2 1 (by decide) (by change
        (v 0 < v 2 ∧ v 2 < v 1) ∨ (v 2 < v 1 ∧ v 1 < v 0) ∨ (v 1 < v 0 ∧ v 0 < v 2); omega),
      next_trigger loc u B 1 0 2 (by decide) (by change
        (v 1 < v 0 ∧ v 0 < v 2) ∨ (v 0 < v 2 ∧ v 2 < v 1) ∨ (v 2 < v 1 ∧ v 1 < v 0); omega)] at h
  change t 2 - t 0 = t 0 - t 1 at h
  calc
    _ = t 0+(t 0+t 0) + ((t 2 - t 0) - (t 0 - t 1)) := by abel
    _ = 0 := by rw [h,sub_self,add_zero,th]

end FormalResearch.Discrete.Tight
