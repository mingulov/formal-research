import FormalResearch.Discrete.FanSpreadRates

/-!
# Variable multiplicities: the full bounded alphabet classification
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n copies N : ι → ℕ} {M : ℕ}

/-- No bound on the number of repeated rows except at width one.
The cap sequence may cross both alphabet thresholds arbitrarily. -/
theorem spread_finite_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (size : ∀ k, N k ≤ M) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) (N k) C) ↔
      spreadRates m n copies N := by
  constructor
  · rintro ⟨_,f⟩
    exact spread_required hd s f
  intro g
  obtain ⟨C,f⟩ := spread_sufficient hd s size g
  refine ⟨C,?_⟩
  intro k P hp V _ q p R e
  exact spread_atomic (f k hp q p R e)

/-- Uniform existence of an arbitrary (possibly correlated) sampler
is equivalent to uniform existence of a product of restrictions of
the reference laws. No equality of optimal constants is assumed. -/
theorem spread_finite_independent (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (size : ∀ k, N k ≤ M) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) (N k) C) ↔
      ∃ C : ℝ, ∀ k, SpreadAll (clusterPattern (copies k) (m k) (n k)) (N k) C := by
  constructor
  · exact fun f => spread_sufficient hd s size ((spread_finite_iff hd s size).mp f)
  rintro ⟨C,f⟩
  refine ⟨C,?_⟩
  intro k P hp V _ q p R e
  exact spread_atomic (f k hp q p R e)

/-- From three letters up the strict less-than-two test is the only
width condition, independent of all multiplicities above width one. -/
theorem spread_ternary_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (low : ∀ k, 3 ≤ N k) (size : ∀ k, N k ≤ M) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) (N k) C) ↔
      spreadSingles m copies ∧
      ∃ x K : ℝ, 1 < x ∧ x < 2 ∧ 1 ≤ K ∧ ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1) := by
  constructor
  · rintro ⟨C,f⟩
    exact ⟨spread_singles hd s (N:=N) (fun k => (by decide : 2 ≤ 3).trans (low k)) f,
      dichotomy_required hd s low f⟩
  rintro ⟨⟨t,h⟩,x,K,a,l,z,u⟩
  refine (spread_finite_iff hd s size).mpr
    ⟨⟨t,fun k _ => h k⟩,⟨K,z,?_⟩,⟨x,K,a,l,z,fun k _ => u k⟩⟩
  intro k _
  refine (u k).trans (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) l.le _) (by positivity)
    (by positivity))
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end FormalResearch.Discrete.Paths.Fan
