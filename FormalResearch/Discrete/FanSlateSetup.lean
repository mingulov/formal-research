import FormalResearch.Discrete.FanCliffExact

/-!
# The exceptional-column regime on the critical alphabet
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

/-- A regime where a high column pays the repeated copies
unless it is the unique exceptional label. -/
structure Slate (R : (Fin 2 → V) → Prop) (v q : Law V)
    (M a b : ℕ) (s : ℝ) (y : V) : Prop where
  size : Fintype.card V ≤ M
  cap : 2 ≤ M
  width : (1/2:ℝ)^a ≤ 1/4
  unit : (M:ℝ)*(1/2)^a=1+(1/2)^a
  scale : 4*rimK M ≤ s
  cost : s ≤ b
  peak : 1/2 ≤ brushCol R v y
  col : q.av (brushCol R v) = 1/2
  row : v.av (brushRow R q) = 1/2
  low : ∀ z, q.p z < (1/2)^a
  rare : ∀ z, 1/2 ≤ brushCol R v z → q.p z < gaugeCut a b s

theorem slate_cap (m : 2 ≤ M) :
    (1:ℝ) ≤ M ∧ 0 < (M:ℝ) ∧
      (1:ℝ) ≤ (M-1:ℕ) ∧ (M:ℝ) ≤ rimK M := by
  have j : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have k : (1:ℝ) ≤ (M-1:ℕ) := by exact_mod_cast (show 1 ≤ M-1 by omega)
  exact ⟨j,zero_lt_one.trans_le j,k,le_mul_of_one_le_right (by positivity) k⟩

theorem slate_small (m : 2 ≤ M) (a : ℕ) (c : s ≤ b) (k : 4*rimK M ≤ s) :
    4*rimK M*gaugeCut a b s ≤ 1 := by
  have l := rim_k m
  have p : 0 < s := by linarith only [l,k]
  have t : gaugeCut a b s ≤ 1/s := by
    apply max_le
    · exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) p.le
    rw [le_div_iff₀ p,mul_comm]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (gauge_half b)
  exact (mul_le_mul_of_nonneg_left t (by linarith only [l] : 0 ≤ 4*rimK M)).trans
    (by rw [← mul_div_assoc,mul_one,div_le_one p];exact k)

theorem slate_tiny (r : Slate R v q M a b s y)
    (e : 1/2 ≤ brushCol R v z) : 4*rimK M*q.p z ≤ 1 :=
  (mul_le_mul_of_nonneg_left (r.rare z e).le (by have := rim_k r.cap;linarith only [this])).trans
    (slate_small r.cap a r.cost r.scale)

end FormalResearch.Discrete.Paths.Fan
