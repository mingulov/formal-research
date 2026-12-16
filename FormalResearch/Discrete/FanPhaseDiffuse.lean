import FormalResearch.Discrete.FanPhaseBase

/-!
# Uniform fixed-density control on the diffuse branch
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

/-- A width cutoff suffices here even with arbitrary extra isolated sites. -/
theorem phase_region (r : ClusterRows A U W J i j) (g : W.card ≤ k)
    (hp : 0 < Paths.density p R) :
    Atomic A p R ((4 * budgetLoss (J.card+1) k)^(J.card+1)) := by
  have b (l : I) : (parents A l).card ≤ k := by
    rw [r.rows]
    split_ifs
    · exact r.size.trans g
    · exact g
    exact Nat.zero_le _
  exact region_upper b (cluster_core r) p R hp

theorem phase_diffuse (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (n : 0 < η) (le : η ≤ 1/8) (hp : 0 < P) (e : Paths.density p R = P)
    (z : x^J.card*(P*(1-P)^(J.card-1)+((J.card-1:ℕ):ℝ)*η) ≤ 1) :
    Atomic A p R (clusterPrice J.card x K η) := by
  by_cases da : J.card ≤ U.card
  · rcases le_total (1+η) ((p 1).mass (clusterZone p R P W.card) + P) with h|h
    · exact enlarge (cluster_large r hd hp e n le h)
        ((le_max_left _ _).trans (le_max_right _ _))
    have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
    have s := finite_rate_lift nx hp pl ((p 1).mass_nonneg _) ((p 1).mass_one _) n h z
    exact enlarge (finite_sparse r hd da hp e nx kc bnd le s h)
      ((le_max_right _ _).trans (le_max_right _ _))
  have g : W.card ≤ ⌈K*x^J.card⌉₊ := by
    have a : (W.card:ℝ) ≤ (⌈K*x^J.card⌉₊:ℝ) := (bnd.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nx.le (by omega))
        (zero_le_one.trans kc))).trans (Nat.le_ceil _)
    exact_mod_cast a
  exact enlarge (phase_region r g (e.symm ▸ hp)) (le_max_left _ _)

theorem phase_diffuse_uniform (hd : 2 ≤ d) (hp : 0 < P)
    (nx : 1 < x) (kc : 1 ≤ K) (u : x^d*(P*(1-P)^(d-1)) < 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = d →
      (W.card:ℝ) ≤ K*x^U.card → AtDensity A P C := by
  obtain ⟨η,n,l,z⟩ := finite_room u
  refine ⟨clusterPrice d x K η,?_⟩
  intro I E _ _ A U W J i j r m b V _ p R e
  subst d
  exact phase_diffuse r hd nx kc b n l hp e z

end FormalResearch.Discrete.Paths.Fan
