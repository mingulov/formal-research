import FormalResearch.Discrete.FanOverlapRay

/-!
# Accounting for a central overlap and its two private parts
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

structure OverlapRows (A : Pattern 2 I E) (i j : I) (U W : Finset I) : Prop where
  separate : i ≠ j
  size : U.card ≤ W.card
  shared : 1 ≤ (U ∩ W).card
  rows : ∀ l, parents A l = if l = i then U else if l = j then W else ∅

def overlapBill (i j : I) (U W : Finset I) (T : Scope 2 I) :=
  ((if i ∈ T 0 then U.card else 0) + (if j ∈ T 0 then W.card else 0)) +
    ((U ∩ W) ∩ T 1).card

omit [Fintype I] in
theorem overlap_count (S T : Finset I) :
    ∑ k ∈ T, (if k ∈ S then (1:ℕ) else 0) = (S ∩ T).card := by
  rw [← sum_filter,show T.filter (fun k => k ∈ S) = S ∩ T by
    ext; simp only [mem_filter,mem_inter,and_comm]]
  simp

theorem overlap_price (r : OverlapRows A i j U W) (T : Scope 2 I) :
    Paths.price (paths A) T = overlapBill i j U W T +
      ((U \ W) ∩ T 1).card + ((W \ U) ∩ T 1).card := by
  have h (k : I) : paths A 1 k = (if k ∈ U ∩ W then 1 else 0) +
      (if k ∈ U \ W then 1 else 0) + (if k ∈ W \ U then 1 else 0) := by
    by_cases u : k ∈ U
    · have f : k ∈ parents A i := by simp [r.rows,u]
      rw [active_price f]
      by_cases w : k ∈ W <;> simp [u,w]
    by_cases w : k ∈ W
    · have f : k ∈ parents A j := by simp [r.rows,r.separate.symm,w]
      rw [active_price f]
      simp [u,w]
    have n : ¬∃ e, A 1 e = k := by
      rintro ⟨e,g⟩
      have v : k ∈ parents A (A 0 e) := mem_row.mpr ⟨e,rfl,g⟩
      rw [r.rows] at v
      split_ifs at v
      · exact u v
      · exact w v
      exact notMem_empty _ v
    simp [u,w,earlier_price,n]
  have f (k : I) : paths A 0 k =
      (if k = i then U.card else 0) + (if k = j then W.card else 0) := by
    rw [later_price,r.rows]
    by_cases a : k = i <;> by_cases b : k = j <;> simp [a,b,r.separate,r.separate.symm]
  rw [Paths.price,Fin.sum_univ_two]
  simp only [overlapBill,h,f,sum_add_distrib,sum_ite_eq',overlap_count,add_assoc]

omit [Fintype V] in
theorem overlap_works (r : OverlapRows A i j U W) {z : Assignment 2 I V}
    (a : ∀ k ∈ U, R (sides (z 1 k) (z 0 i)))
    (b : ∀ k ∈ W, R (sides (z 1 k) (z 0 j))) : fits A R z := by
  rw [← scan_parents]
  intro x y h
  rw [r.rows] at h
  split_ifs at h with u v
  · subst y; exact a x h
  · subst y; exact b x h
  exact (notMem_empty _ h).elim

end FormalResearch.Discrete.Paths.Fan
