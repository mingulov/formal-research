import FormalResearch.Discrete.FanPhaseDiffuse

/-!
# A sufficient bound at every individual cap, including nonmultiples of three
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ}

theorem phase_sufficient (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (od : PhaseOdds P t) (kc : 1 ≤ K) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ), 3 ≤ N →
      ClusterRows A U W J i j → J.card = d →
      phaseRate d U.card W.card (N/3) P t ≤ K → FiniteAt A N P C := by
  obtain ⟨x,n,e,u⟩ := phase_base hd hp pl od
  have a : 1 ≤ K*2^(d-1) := one_le_mul_of_one_le_of_one_le kc (one_le_pow₀ (by norm_num))
  obtain ⟨C,v⟩ := phase_diffuse_uniform hd hp n a u
  refine ⟨max C (max (clusterLargePrice d (1/8)) (128*(2*phaseBill d P K))),?_⟩
  intro I E _ _ A U W J i j N h r len w V _ size p R eq
  rw [phaseRate,phaseCount] at w
  rcases le_total (N/3) (finiteSize t U.card) with l|l
  · rw [min_eq_left l] at w
    subst d
    have z : Fintype.card V ≤ 5*(N/3) := size.trans (by omega)
    exact enlarge (phase_diagonal r hd hp eq z w) (le_max_right _ _)
  rw [min_eq_right l] at w
  have z := phase_width (show 1 ≤ d by omega) od.1 hp n kc e w
  exact enlarge (v A U W J i j r len z p R eq) (le_max_left _ _)

end FormalResearch.Discrete.Paths.Fan
