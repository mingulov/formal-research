import FormalResearch.Discrete.FanFiniteDraw

/-!
# Charging all repetitions in both independent samples
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

theorem finite_large_gap {x y : ℝ} (k₁ : 1 ≤ k) (k₂ : k ≤ d)
    (n : 0 ≤ x) (l : x ≤ 1) (v : x ≤ y) :
    x^k + (y-x)*x^(d-1) ≤ y^k := by
  have h := pow_le_pow_of_le_one n l (Nat.sub_le_sub_right k₂ 1)
  have t := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr v)
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n v (k-1)) (n.trans v)
  rw [← pow_succ',Nat.sub_add_cancel k₁] at u
  rw [show x^k = x*x^(k-1) by rw [← pow_succ',Nat.sub_add_cancel k₁]]
  linarith only [t,u]

theorem finite_grid_average (w : Law Bool) (U J : Finset I) (n : J.Nonempty)
    (g : w.p true ≤ γ) (b : (U.card:ℝ)/m ≤ (γ-w.p true)*w.p true^(J.card-1))
    (y : I → FiniteLetter m) :
    (iid (Fin m × Fin m) w).av (fun f => finiteGrid f U J y) ≤
      finiteRead (fun v : FiniteLetter m => v.1 = 0) Prod.snd (γ^U.card) J y := by
  unfold finiteGrid finiteHigh finiteRead
  by_cases a : ∀ i ∈ J, (y i).1 = 0
  · rw [if_pos a]
    simp only [if_pos a]
    refine (finite_matrix_average w U J y).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    apply pow_le_pow_left₀ (by exact add_nonneg (pow_nonneg (w.nn _) _) (by positivity))
    refine le_trans (add_le_add_right b _) ?_
    exact finite_large_gap (card_pos.mpr (n.image _)) card_image_le (w.nn _) (by rw [← Law.mass_single]; exact w.mass_one _) g
  simp only [if_neg a,Law.av_const,le_refl]

theorem finite_chance_average (w : Law Bool) (q : Law (Fin 3)) (U J : Finset I)
    (n : J.Nonempty) (g : w.p true ≤ γ)
    (b : (U.card:ℝ)/m ≤ (γ-w.p true)*w.p true^(J.card-1)) :
    (iid (Fin m × Fin m) w).av (fun f => finiteChance f q U J) ≤
      (q.p 0 * (γ^U.card + (J.card:ℝ)/m))^J.card := by
  let G := fun v : FiniteLetter m => v.1 = 0
  have e : (finiteSplit m q).mass G = q.p 0 :=
    (finite_first m q (fun r => r = 0)).trans (q.mass_single 0)
  unfold finiteChance
  rw [Law.av_comm,← e]
  refine ((iid I (finiteSplit m q)).av_le (finite_grid_average w U J n g b)).trans ?_
  exact finite_occupancy _ G Prod.snd (pow_nonneg ((w.nn true).trans g) _)
    (by intro B; rw [e,← Law.mass_single]; exact (finite_product q (fun r => r = 0) B).le)
    J le_rfl

end FormalResearch.Discrete.Paths.Fan
