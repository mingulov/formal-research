import FormalResearch.Discrete.FanGameSwitch

/-!
# What changes for unweighted square incidence matrices?
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M t : ℕ} [Nonempty V]

def gamePrior (V : Type) [Fintype V] [Nonempty V] (_ : Fin 2) := uniform V

theorem game_max (q : Law V) {f : V → ℝ} (e : q.av f = P) :
    ∃ i, P ≤ f i := by
  obtain ⟨i,_,g⟩ := exists_max_image univ f univ_nonempty
  exact ⟨i,e.ge.trans (q.av_bound fun x => g x (mem_univ _))⟩

theorem game_cost (size : Fintype.card V ≤ M) (x : V) :
    1 ≤ (1+(M:ℝ))*(uniform V).p x := by
  change 1 ≤ (1+(M:ℝ))*(Fintype.card V:ℝ)⁻¹
  rw [← div_eq_mul_inv,one_le_div (by positivity)]
  exact le_trans (by exact_mod_cast size : (Fintype.card V:ℝ) ≤ M) (le_add_of_nonneg_left zero_le_one)

/-- A high-degree column costs exactly one at all widths with M P^a ≤ 1. -/
theorem game_square_unit (r : ClusterRows A U W J i j) (hp : 0 < P)
    (size : Fintype.card V ≤ M) (e : Paths.density (gamePrior V) R = P)
    (b : (M:ℝ)*P^U.card ≤ 1) :
    Spread A (gamePrior V) R 1 := by
  obtain ⟨x,h⟩ := game_max (gamePrior V 0) ((brush_means _ _).2.trans e)
  have g : P^U.card ≤ (gamePrior V 0).p x := by
    change _ ≤ (Fintype.card V:ℝ)⁻¹
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (pow_nonneg hp.le _)) b
  rw [← exp_zero]
  exact spread_column r hp e le_rfl le_rfl (v:=x)
    (by simpa using h) (by simpa using g) (by simp)

theorem game_square_limited (r : ClusterRows A U W J i j) (hp : 0 < P)
    (size : Fintype.card V ≤ M) (e : Paths.density (gamePrior V) R = P)
    (b : min J.card (W.card-1) ≤ t) :
    Spread A (gamePrior V) R (exp ((2*(t:ℝ)+3)*M)) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block (gamePrior V)) R
  have a := card_pos.mpr (show U.Nonempty from ⟨i,(cluster_shared r).1⟩)
  rcases le_or_gt J.card t with d|d
  · obtain ⟨y,h⟩ := game_max (gamePrior V 0) ((brush_means _ _).2.trans e)
    refine spread_column r hp e le_rfl (Nat.cast_nonneg M) (v:=y)
      (by simpa using h) ((pow_le_one₀ hp.le pl).trans (game_cost size y)) ?_
    simp only [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show J.card+1 ≤ 2*t+3 by omega)) (Nat.cast_nonneg _)
  obtain ⟨x,h⟩ := game_max (gamePrior V 1) ((brush_means _ _).1.trans e)
  have u : P^U.card ≤ brushRow R (gamePrior V 0) x := by
    exact le_trans (by simpa using pow_le_pow_of_le_one hp.le pl a) h
  refine spread_flat r hp e (Nat.cast_nonneg M) le_rfl
    (X:=fun v => v=x) (Y:=fun v => R (sides x v))
    (by rw [Law.mass_single];exact pl.trans (game_cost size x))
    (by rw [add_zero,one_mul];exact u)
    (fun s t _ _ f g => f.symm ▸ g) ?_
  rw [mul_zero,add_zero]
  have k : U.card+W.card+1 ≤ 2*t+3 := by have := r.size; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (Nat.cast_nonneg _)

end FormalResearch.Discrete.Paths.Fan
