import FormalResearch.Discrete.FanClusterStrict

/-!
# A common cap for all smaller repeated blocks
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x : ℝ}

theorem cluster_subpair (r : ClusterRows A U W J i j) (n : J.card = 1)
    (nx : 1 < x) (l : x < 2) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card) :
    Universal A (overlapPrice (2-x) (K*x)) := by
  obtain ⟨s,hs⟩ := card_eq_one.mp n
  have t : s ≠ j := by
    intro f
    exact r.separate (by simp [hs,f])
  have q : OverlapRows A s j U W :=
    ⟨t,r.size,by simp [r.shared],fun k => by simp only [r.rows,hs,mem_singleton]⟩
  have v : 0 < 2-x := by linarith
  have u : 2-x < 1 := by linarith
  apply overlap_upper q v u (one_le_mul_of_one_le_of_one_le kc nx.le)
  rw [r.shared,card_singleton,overlap_one v u,sub_sub_cancel,mul_assoc,← pow_succ',
    Nat.sub_add_cancel (card_pos.mpr ⟨i,(cluster_shared r).1⟩)]
  exact bnd

theorem cluster_below (k₁ : 2 ≤ k) (k₂ : k < d) (nx : 1 < x)
    (v : x^(d-1)*clusterBound (d-1) < 1) : x^k*clusterBound k < 1 := by
  rcases eq_or_lt_of_le (show k ≤ d-1 by omega) with e|l
  · rwa [e]
  exact cluster_smaller k₁ l nx v.le

theorem cluster_shorter (hd : 3 ≤ d) (nx : 1 < x) (kc : 1 ≤ K)
    (v : x^(d-1)*clusterBound (d-1) < 1) (k : ℕ) (hk : k < d) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = k →
      (W.card:ℝ) ≤ K*x^U.card → Universal A C := by
  by_cases r : 2 ≤ k
  · exact cluster_sufficient r nx kc (cluster_below r hk nx v)
  have t := cluster_two (cluster_below (k:=2) le_rfl hd nx v)
  refine ⟨overlapPrice (2-x) (K*x),?_⟩
  intro I E _ _ A U W J i j h a b
  have z := card_pos.mpr h.nonempty
  intro V _ p R hp
  exact cluster_subpair h (by omega) nx t kc b p R hp

theorem cluster_at_most (hd : 3 ≤ d) (nx : 1 < x) (kc : 1 ≤ K)
    (v : x^(d-1)*clusterBound (d-1) < 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card < d →
      (W.card:ℝ) ≤ K*x^U.card → Universal A C := by
  choose C t using (fun k : Fin d => cluster_shorter hd nx kc v k k.isLt)
  let : NeZero d := ⟨by omega⟩
  obtain ⟨k,_,m⟩ := exists_max_image univ C univ_nonempty
  refine ⟨C k,?_⟩
  intro I E _ _ A U W J i j r n b V _ p R hp
  exact enlarge (t ⟨J.card,n⟩ A U W J i j r rfl b p R hp) (m _ (mem_univ _))

end FormalResearch.Discrete.Paths.Fan
