import FormalResearch.Discrete.FanAperturePeak

/-!
# A uniform factor above any threshold greater than one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

def apertureTail (A : Pattern 2 I E) (N : ℕ) (Q C : ℝ) :=
  ∀ {P : ℝ}, Q ≤ P → SpreadAt A N P C

theorem aperture_tail_upper (d : ℕ) (q : 1/2 < Q) (m : 1 ≤ M) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ), ClusterRows A U W J i j → J.card = d →
        N ≤ M → apertureTail A N Q C := by
  let K := max 2 (spreadReserve M/((Q-1/2)/2))
  have z : 2 ≤ K := le_max_left _ _
  have w : spreadReserve M/((Q-1/2)/2) ≤ K := le_max_right _ _
  have g (b : ℕ) (h : K ≤ b) : spreadReserve M/b ≤ (Q-1/2)/2 := by
    have n : (0:ℝ) < b := by linarith
    rw [div_le_iff₀ n,mul_comm]
    exact (div_le_iff₀ (by linarith only [q])).mp (w.trans h)
  let B := (2*K+1)*(2*M)+(d:ℝ)+1
  let F := (K+1)*(M/(Q-1/2))+1+(d:ℝ)*(2/(Q-1/2))+8*M
  let G := 2*spreadReserve M+1+1/(Q-1/2)+8*M
  let C := max (max 0 B) (max F G)
  refine ⟨exp C,?_⟩
  intro I E _ _ A U W J i j N s len n P l V _ size p R e
  have hp : 0 < P := by linarith
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  rcases pl.eq_or_lt with u|u
  · exact spread_unity s (e.trans u) ((le_max_left _ _).trans (le_max_left _ _))
  rcases le_total (W.card:ℝ) K with b|b
  · have t := spread_short s hp u e (size.trans n) b (Nat.cast_nonneg d)
      (fun _ => by rw [len])
    exact spread_enlarge t (exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  rcases le_total (U.card:ℝ) K with a|a
  · have t := aperture_peak_short s len q l u e (size.trans n) a
      ((div_le_div_of_nonneg_right (spread_reserve m) (Nat.cast_nonneg _)).trans (g _ b))
    exact spread_enlarge t (exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have y : 2 ≤ U.card := by exact_mod_cast z.trans a
  exact spread_enlarge (spread_above s q l u e (size.trans n) m y (g _ a))
    (exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _)))

end FormalResearch.Discrete.Paths.Fan
