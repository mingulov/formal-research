import FormalResearch.Discrete.FanPhaseLow

/-!
# Above the switch the cap recovers the strict fixed-density test
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ} {ι : Type} {m n N : ι → ℕ}

/-- A sufficiently large cap carries the full fixed-density test. -/
theorem phase_rich_iff (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k)
    (u : (1-P)/P < t) (v : ∀ k, 3*finiteSize t (m k+1) ≤ N k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      ∃ x K : ℝ, 1 < x ∧ x^d*(P*(1-P)^(d-1)) < 1 ∧ 1 ≤ K ∧
        ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1) := by
  constructor
  · intro h
    obtain ⟨B,K,od,kc,g⟩ := (phase_exact hd hp pl s l).mp h
    let z := min B t
    have f : 1-P < z*P :=
      (div_lt_iff₀ hp).mp (lt_min ((div_lt_iff₀ hp).mpr od.2.1) u)
    have a : 1 < z := (mul_lt_mul_iff_left₀ hp).mp (by linarith only [f,pl])
    have b : z*P ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans od.2.2
    obtain ⟨x,nx,e,w⟩ := phase_base hd hp (by linarith only [pl])
      (show PhaseOdds P z from ⟨a,f,b⟩)
    refine ⟨x,K*2^(d-1),nx,w,
      one_le_mul_of_one_le_of_one_le kc (one_le_pow₀ (by norm_num)),?_⟩
    intro k
    have y : finiteSize z (m k+1) ≤ phaseCount B (m k+1) (N k/3) := by
      have i := v k
      refine le_min (le_trans ?_ (show finiteSize t (m k+1) ≤ N k/3 by omega)) ?_
      · exact Nat.floor_mono (pow_le_pow_left₀ (zero_le_one.trans a.le) (min_le_right _ _) _)
      exact Nat.floor_mono (pow_le_pow_left₀ (zero_le_one.trans a.le) (min_le_left _ _) _)
    have j : phasePrice d (m k+1) (n k+1) (finiteSize z (m k+1)) P ≤ K := by
      refine le_trans ?_ (g k)
      unfold phaseRate phasePrice
      gcongr
    have i := phase_width (show 1 ≤ d by omega) a hp nx kc e j
    push_cast at i
    exact i
  rintro ⟨x,K,nx,w,kc,g⟩
  obtain ⟨C,y⟩ := phase_diffuse_uniform hd hp nx kc w
  refine ⟨C,?_⟩
  intro k V _ _ p R e
  obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
  refine y _ _ _ _ _ _ (cluster_shape (by omega) (s k)) len ?_ p R e
  rw [i,j]
  push_cast
  exact g k

end FormalResearch.Discrete.Paths.Fan
