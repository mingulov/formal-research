import FormalResearch.Discrete.FanClusterSmall

/-!
# A uniform simultaneous sampler for the full subcritical range
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x η : ℝ}

def clusterPrice (d : ℕ) (x K η : ℝ) :=
  max ((4 * budgetLoss (d+1) ⌈K*x^d⌉₊)^(d+1))
    (max (clusterLargePrice d η) (128*(clusterMaxFee d x K/retained d)))

theorem cluster_core (r : ClusterRows A U W J i j) : (core A).card ≤ J.card+1 := by
  have s : core A ⊆ insert j J := by
    intro k hk
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hk
    have v := (child_iff A t k).mp ht
    rw [r.rows] at v
    by_contra n
    simp only [mem_insert,not_or] at n
    rw [if_neg n.2,if_neg n.1] at v
    exact notMem_empty _ v
  exact (card_le_card s).trans_eq (card_insert_of_notMem r.separate)

theorem cluster_upper (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (n : 0 < η) (le : η ≤ 1/8) (z : x^J.card*((1+η)^J.card*clusterBound J.card) ≤ 1) :
    Universal A (clusterPrice J.card x K η) := by
  intro V _ p R hp
  by_cases da : J.card ≤ U.card
  · rcases le_total (1+η) ((p 1).mass (clusterZone p R (Paths.density p R) W.card) +
        Paths.density p R) with h|h
    · exact enlarge (cluster_large r hd hp rfl n le h)
        ((le_max_left _ _).trans (le_max_right _ _))
    exact enlarge (cluster_small r hd da hp rfl nx kc bnd le z h)
      ((le_max_right _ _).trans (le_max_right _ _))
  have g : W.card ≤ ⌈K*x^J.card⌉₊ := by
    have a : (W.card:ℝ) ≤ (⌈K*x^J.card⌉₊:ℝ) := (bnd.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nx.le (by omega))
        (zero_le_one.trans kc))).trans (Nat.le_ceil _)
    exact_mod_cast a
  have t (k : I) : (parents A k).card ≤ ⌈K*x^J.card⌉₊ := by
    rw [r.rows]
    split_ifs
    · exact r.size.trans g
    · exact g
    exact Nat.zero_le _
  exact enlarge (region_upper t (cluster_core r) p R hp) (le_max_left _ _)

theorem cluster_sufficient (hd : 2 ≤ d) (nx : 1 < x) (kc : 1 ≤ K)
    (z : x^d*clusterBound d < 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I),
      ClusterRows A U W J i j → J.card = d → (W.card:ℝ) ≤ K*x^U.card → Universal A C := by
  obtain ⟨η,n,l,q⟩ := cluster_room z
  refine ⟨clusterPrice d x K η,?_⟩
  intro I E _ _ A U W J i j r h b
  subst d
  exact cluster_upper r hd nx kc b n l q

end FormalResearch.Discrete.Paths.Fan
