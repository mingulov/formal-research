import FormalResearch.Discrete.FanClusterSupply

/-!
# A complete repeated block joined at one vertex to a large reverse star
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
structure ClusterRows (A : Pattern 2 I E) (U W J : Finset I) (i j : I) : Prop where
  nonempty : J.Nonempty
  separate : j ∉ J
  shared : U ∩ W = {i}
  size : U.card ≤ W.card
  rows : ∀ k, parents A k = if k ∈ J then U else if k = j then W else ∅

theorem cluster_shared (r : ClusterRows A U W J i j) : i ∈ U ∧ i ∈ W :=
  mem_inter.mp (by rw [r.shared]; exact mem_singleton_self _)

theorem cluster_repeats (r : ClusterRows A U W J i j) : Repeats A U J :=
  fun k hk => by rw [r.rows,if_pos hk]

def clusterBill (U J : Finset I) (T : Scope 2 I) :=
  U.card * (J ∩ T 0).card + (U ∩ T 1).card

theorem cluster_price (r : ClusterRows A U W J i j) (T : Scope 2 I) :
    Paths.price (paths A) T = clusterBill U J T +
      (if j ∈ T 0 then W.card else 0) + ((W \ U) ∩ T 1).card := by
  have u (k : I) : paths A 1 k = (if k ∈ U then 1 else 0) +
      (if k ∈ W \ U then 1 else 0) := by
    by_cases h : k ∈ U
    · obtain ⟨s,hs⟩ := r.nonempty
      rw [active_price (show k ∈ parents A s by rw [cluster_repeats r s hs]; exact h)]
      simp [h]
    by_cases w : k ∈ W
    · rw [active_price (show k ∈ parents A j by simp [r.rows,r.separate,w])]
      simp [h,w]
    have n : ¬∃ e, A 1 e = k := by
      rintro ⟨e,g⟩
      have v : k ∈ parents A (A 0 e) := mem_row.mpr ⟨e,rfl,g⟩
      rw [r.rows] at v
      split_ifs at v
      · exact h v
      · exact w v
      exact notMem_empty _ v
    simp [h,w,earlier_price,n]
  have v (k : I) : paths A 0 k =
      U.card * (if k ∈ J then 1 else 0) + (if k = j then W.card else 0) := by
    rw [later_price,r.rows]
    by_cases a : k = j
    · simp [a,r.separate]
    by_cases b : k ∈ J <;> simp [a,b]
  rw [Paths.price,Fin.sum_univ_two]
  simp only [u,v,clusterBill,sum_add_distrib,← mul_sum,sum_ite_eq',overlap_count]
  omega

omit [Fintype V] in
theorem cluster_works (r : ClusterRows A U W J i j) {z : Assignment 2 I V}
    (u : repeated R U J z) (v : R (sides (z 1 i) (z 0 j)))
    (w : ∀ k ∈ W \ U, R (sides (z 1 k) (z 0 j))) : fits A R z := by
  rw [← scan_parents]
  intro x y h
  rw [r.rows] at h
  split_ifs at h with a b
  · exact u y a x h
  · subst y
    by_cases l : x ∈ U
    · have t : x ∈ U ∩ W := mem_inter.mpr ⟨l,h⟩
      rw [r.shared,mem_singleton] at t
      subst x
      exact v
    exact w x (mem_sdiff.mpr ⟨h,l⟩)
  exact (notMem_empty _ h).elim

end FormalResearch.Discrete.Paths.Fan
