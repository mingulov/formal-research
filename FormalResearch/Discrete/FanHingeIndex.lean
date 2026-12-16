import FormalResearch.Discrete.FanMesaExact

/-!
# Cost of the ternary term near a slope
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

/-- The load normalization only changes the index by a short-width factor. -/
theorem hinge_index (a : ℕ) (w : 1 ≤ b) :
    (1/2)^a*mesaL b ≤ gaugeIndex (gaugeLoad a b) ∧
      gaugeIndex (gaugeLoad a b) ≤ mesaL b := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast w
  have bp' := zero_lt_one.trans_le bp
  let t := gaugeLoad a b
  have q : t ≤ b := max_le bp (mul_le_of_le_one_right bp'.le
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have i : 1 ≤ t := le_max_left _ _
  have p := zero_lt_one.trans_le i
  have c : (b:ℝ)*(1/2)^a ≤ t := le_max_right _ _
  have l := log_nonneg i
  have n := log_nonneg bp
  change (1/2)^a*((b:ℝ)/(1+log b)) ≤ t/(1+log t) ∧
    t/(1+log t) ≤ (b:ℝ)/(1+log b)
  constructor
  · rw [← mul_div_assoc,mul_comm ((1/2:ℝ)^a)]
    exact div_le_div₀ p.le c (by positivity) (add_le_add le_rfl (log_le_log p q))
  have h := log_le_sub_one_of_pos (div_pos bp' p)
  rw [log_div bp'.ne' p.ne'] at h
  have j := mul_le_mul_of_nonneg_right h p.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne'] at j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [j,mul_le_mul_of_nonneg_right q l]

theorem hinge_gauge (a : ℕ) (w : 1 ≤ b) (n : 1 ≤ d) :
    gaugeFactor a b d ≤ mesaL b ∧
      ∀ K : ℝ, 1 ≤ K → mesaL b ≤ K^d →
        mesaL b ≤ K/(1/2)^a*gaugeFactor a b d := by
  obtain ⟨s,p,r,e,_⟩ := gauge_split n
    (gauge_index (show 1 ≤ gaugeLoad a b from le_max_left _ _)).1
  obtain ⟨i,j⟩ := hinge_index a w
  rw [gaugeFactor,r]
  constructor
  · exact le_trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ p)) p)
      (e.le.trans j)
  intro K h z
  have k : s ≤ K := by
    by_contra! b'
    have g := pow_lt_pow_left₀ b' (zero_le_one.trans h) (show d ≠ 0 by omega)
    exact g.not_ge ((le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ p)) p).trans
      (e.le.trans (j.trans z)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (mesaL b),mul_comm K]
  exact i.trans (e.ge.trans (mul_le_mul_of_nonneg_left k (zero_le_one.trans (one_le_pow₀ p))))

end FormalResearch.Discrete.Paths.Fan
