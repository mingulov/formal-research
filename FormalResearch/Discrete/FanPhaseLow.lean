import FormalResearch.Discrete.FanPhaseUnrounded

/-!
# Below the switch the exact price includes the complete alphabet factor
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ} {N : ℕ}

def phaseRaw (d a b N : ℕ) (P : ℝ) :=
  ((b:ℝ)*P^a)^d*(N:ℝ)^(d-1)

theorem phase_small_score (hp : 0 < P) (pl : P ≤ 1/2) (h : (1-P)/P < t)
    (u : 1 ≤ L) (l : (N:ℝ) ≤ L*((1-P)/P)^a) (d b : ℕ) :
    phaseRaw d a b N P ≤ L^(d-1)*phaseScore d a b N P t := by
  have a₀ : 0 ≤ (1-P)/P := div_nonneg (by linarith only [pl]) hp.le
  have v : (N:ℝ) ≤ L*min (N:ℝ) (t^a) := by
    rcases le_total (N:ℝ) (t^a) with g|g
    · rw [min_eq_left g]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) u
    rw [min_eq_right g]
    exact l.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀ h.le a) (zero_le_one.trans u))
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) v (d-1)) (by positivity : 0 ≤ ((b:ℝ)*P^a)^d)) ?_
  rw [mul_pow L,mul_left_comm]
  exact le_rfl

/-- Includes caps at a constant times the critical odds to the power a.
In particular no polynomial cushion is lost at that endpoint. -/
theorem phase_low_iff {ι : Type} {m n N : ι → ℕ}
    (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k)
    (u : 1 ≤ L) (v : ∀ k, (N k:ℝ) ≤ L*((1-P)/P)^(m k+1)) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k, phaseRaw d (m k+1) (n k+1) (N k) P ≤ K := by
  rw [phase_iff hd hp pl s l]
  constructor
  · rintro ⟨t,K,q,c,a⟩
    refine ⟨L^(d-1)*K,one_le_mul_of_one_le_of_one_le (one_le_pow₀ u) c,?_⟩
    intro k
    exact (phase_small_score hp pl q u (v k) d _).trans
      (mul_le_mul_of_nonneg_left (a k) (by positivity))
  rintro ⟨K,c,a⟩
  have b : (1-P)/P < 1/P := (div_lt_div_iff_of_pos_right hp).mpr (by linarith only [hp])
  refine ⟨1/P,K,b,c,?_⟩
  intro k
  refine le_trans ?_ (a k)
  unfold phaseScore phaseRaw
  gcongr
  exact min_le_left _ _

end FormalResearch.Discrete.Paths.Fan
