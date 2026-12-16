import FormalResearch.Discrete.FanGameExact

/-!
# A sharp density switch for a fixed repeated width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- Positive actual width a, rather than the canonical predecessor. -/
def gameSafe (a : ℕ) (P : ℝ) :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ d n : ℕ, 1 ≤ d → a-1 ≤ n →
    FiniteAt (clusterPattern d (a-1) n) M P C

theorem game_safe_iff (na : 1 ≤ a) (hp : 0 < P) (pl : P < 1) :
    gameSafe a P ↔ P^(a+1) ≤ 2*P-1 := by
  rw [pow_succ']
  constructor
  · intro h
    by_contra! l
    obtain ⟨V,_,p,R,e,n⟩ := game_witness hp pl na l
    obtain ⟨C,g⟩ := h (Fintype.card V)
    have u := (game_instance_iff (m:=a-1) hp e).mp
      ⟨C,fun d b v w => g d b v w le_rfl p R e⟩
    rw [Nat.sub_add_cancel na] at u
    exact n u
  intro l M
  have k : 2 ≤ a := by
    by_contra! z
    rw [show a=1 by omega,pow_one] at l
    linarith only [l,sq_pos_of_pos (sub_pos.mpr pl)]
  obtain ⟨C,g⟩ := game_upper M hp pl k l
  refine ⟨C,?_⟩
  intro d n v w V _ size p R e
  have u := (cluster_sizes d (a-1) n).2.1.trans (Nat.sub_add_cancel na)
  exact spread_atomic (g _ _ _ _ _ _ (cluster_shape v w) u size p R e)

theorem game_golden (hp : 0 < P) (pl : P < 1) :
    gameSafe 2 P ↔ (Real.sqrt 5 - 1)/2 ≤ P := by
  rw [game_safe_iff (by decide) hp pl]
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have g : (Real.sqrt 5 - 1)/2 ≤ P ↔ 0 ≤ P^2+P-1 := by
    constructor
    · intro h
      linarith only [z,mul_nonneg
        (by linarith only [h] : 0 ≤ 2*P+1-Real.sqrt 5)
        (by positivity : 0 ≤ 2*P+1+Real.sqrt 5)]
    intro h
    by_contra! n
    linarith only [z,h,mul_pos (by linarith : 0 < Real.sqrt 5-(2*P+1))
      (by positivity : 0 < Real.sqrt 5+(2*P+1))]
  rw [g]
  have l := sub_pos.mpr pl
  change P^3 ≤ 2*P-1 ↔ 0 ≤ P^2+P-1
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right
      (by linarith only [h] : 0 ≤ (1-P)*(P^2+P-1)) l
  intro h
  linarith only [mul_nonneg l.le h]

end FormalResearch.Discrete.Paths.Fan
