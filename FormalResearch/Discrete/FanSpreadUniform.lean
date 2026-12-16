import FormalResearch.Discrete.FanSpreadAbove

/-!
# A single finite-alphabet bound for every repetition count
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ} {x : ℝ}

/-- Uniform construction for every labelled pattern with the stated
rows, not just the canonical family. No bound at all on the number of
copies is used when the smaller width exceeds one. -/
theorem spread_uniform (m : 1 ≤ M) (nx : 1 < x) (xl : x < 2) (kc : 1 ≤ K)
    (t : ℕ) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j →
        (U.card = 1 → J.card ≤ t) → (W.card:ℝ) ≤ K*x^U.card → SpreadAll A M C := by
  have z := zero_lt_one.trans nx
  obtain ⟨Q,q,l⟩ := exists_between ((lt_div_iff₀ z).mpr
    (by linarith only [xl] : 1/2*x < 1))
  have qn : 0 < Q := by linarith only [q]
  have l' : x*Q < 1 := by rw [mul_comm]; exact (lt_div_iff₀ z).mp l
  obtain ⟨N,f⟩ := spread_cutoff nx kc qn l' M
  obtain ⟨L,s⟩ := exists_nat_gt (spreadReserve M/((Q-1/2)/2))
  let T := N+L+2
  let B := K*x^T
  let F := (2*B+1)*(2*M)+(t:ℝ)+1
  let G := 2*spreadReserve M+1+1/(Q-1/2)+8*M
  let C := max 3 (max F G)
  have n : 3 ≤ C := le_max_left _ _
  refine ⟨exp C,?_⟩
  intro I E _ _ A U W J i j r d b P hp V _ size p R e
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  rcases pl.eq_or_lt with u|u
  · exact spread_unity r (e.trans u) (by linarith only [n])
  rcases le_total U.card T with a|a
  · have w : (W.card:ℝ) ≤ B := b.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nx.le a) (zero_le_one.trans kc))
    have j' (v : U.card=1) : (J.card:ℝ) ≤ t := by exact_mod_cast d v
    have g := spread_short r hp u e size w (Nat.cast_nonneg _) j'
    exact spread_enlarge g (exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  rcases le_total P Q with y|y
  · have g := spread_below r hp e size m (f _ (by unfold T at a; omega) _ b P hp y)
    exact spread_enlarge g (exp_le_exp.mpr n)
  have len : 2 ≤ U.card := by unfold T at a; omega
  have w : spreadReserve M/U.card ≤ (Q-1/2)/2 := by
    have k : (L:ℝ) ≤ U.card := by exact_mod_cast (show L ≤ U.card by unfold T at a; omega)
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by linarith only [q])).mp (s.le.trans k)
  exact spread_enlarge (spread_above r q y u e size m len w)
    (exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _)))

end FormalResearch.Discrete.Paths.Fan
