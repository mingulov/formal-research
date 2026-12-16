import FormalResearch.Discrete.FanPhaseExact

/-!
# Removing every rounding convention from the criterion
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

def phaseScore (d a b N : ℕ) (P t : ℝ) :=
  ((b:ℝ)*P^a)^d*(min (N:ℝ) (t^a))^(d-1)

theorem phase_score_range (hp : 0 < P) (ht : 1 < t) (l : 3 ≤ N) (d a b : ℕ) :
    phaseRate d a b (N/3) P t ≤ phaseScore d a b N P t ∧
      phaseScore d a b N P t ≤ 5^(d-1)*phaseRate d a b (N/3) P t := by
  let m := phaseCount t a (N/3)
  have v : m ≤ N/3 := min_le_left _ _
  have w : m ≤ finiteSize t a := min_le_right _ _
  have e : (m:ℝ) ≤ min (N:ℝ) (t^a) :=
    le_min (by exact_mod_cast (by omega : m ≤ N))
      ((Nat.cast_le.mpr w).trans (finite_size ht a).2.2)
  have y : min (N:ℝ) (t^a) ≤ 5*m := by
    rcases le_total (N/3) (finiteSize t a) with h|h
    · have a : m = N/3 := min_eq_left h
      exact (min_le_left _ _).trans (by exact_mod_cast (by omega : N ≤ 5*m))
    have g : m = finiteSize t a := min_eq_right h
    refine (min_le_right _ _).trans ((finite_size ht a).2.1.trans ?_)
    rw [g]
    linarith only [Nat.cast_nonneg (α:=ℝ) (finiteSize t a)]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e _)
      (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y (d-1))
    (by positivity : 0 ≤ ((b:ℝ)*P^a)^d)) ?_
  rw [mul_pow (5:ℝ),mul_left_comm]
  exact le_rfl

/-- Fixed P≤1/2, widths m+1 and n+1, any caps at least three.
The same t and K must work for all indices, including oscillating sequences. -/
theorem phase_iff {ι : Type} {m n N : ι → ℕ}
    (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      ∃ t K : ℝ, (1-P)/P < t ∧ 1 ≤ K ∧
        ∀ k, phaseScore d (m k+1) (n k+1) (N k) P t ≤ K := by
  rw [phase_exact hd hp pl s l]
  constructor
  · rintro ⟨t,K,od,kc,b⟩
    refine ⟨t,5^(d-1)*K,(div_lt_iff₀ hp).mpr od.2.1,
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) kc,?_⟩
    intro k
    exact (phase_score_range hp od.1 (l k) d _ _).2.trans
      (mul_le_mul_of_nonneg_left (b k) (by positivity))
  rintro ⟨t,K,z,kc,b⟩
  let u := min t (1/P)
  have v : 1-P < u*P := (div_lt_iff₀ hp).mp
    (lt_min z ((div_lt_div_iff_of_pos_right hp).mpr (by linarith only [hp])))
  have nu : 1 < u := (mul_lt_mul_iff_left₀ hp).mp (by linarith only [v,pl])
  have lu : u*P ≤ 1 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨u,K,⟨nu,v,lu⟩,kc,?_⟩
  intro k
  refine (phase_score_range hp nu (l k) d _ _).1.trans (le_trans ?_ (b k))
  unfold phaseScore
  have h : u ≤ t := min_le_left _ _
  gcongr

end FormalResearch.Discrete.Paths.Fan
