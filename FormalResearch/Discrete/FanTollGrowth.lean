import FormalResearch.Discrete.FanTollLow

/-!
# A full half-density dichotomy, including width one
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

/-- Failure of the pointwise guarantee furnishes one fixed instance
with exponential growth in the smaller of the two long parameters. -/
theorem toll_growth (v : 1 ≤ a) (p : 0 < P) (z : ¬ tollFixed a M P) :
    ∃ (V : Type) (_ : Fintype V), Fintype.card V ≤ M ∧
      ∃ (q : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (K : ℝ),
        Paths.density q R = P ∧ 1 < K ∧
        ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → ∀ C : ℝ,
          Atomic (clusterPattern d (a-1) b) q R C → K^min d b ≤ (M:ℝ)^2*C := by
  by_contra! g
  apply z
  intro V _ size q R e
  rw [game_instance_iff p e,Nat.sub_add_cancel v]
  by_contra! f
  obtain ⟨K,t,h⟩ := game_unbounded p e f
  obtain ⟨d,b,l,w,C,c,o⟩ := g V inferInstance size q R K e t
  obtain ⟨x,y,u⟩ := cluster_sizes d (a-1) b
  have j := h _ _ _ _ _ _ C (cluster_shape l w) (y.trans (Nat.sub_add_cancel v)) c
  rw [x,u,Nat.add_sub_cancel] at j
  have nc := (pos_of_mul_pos_right ((pow_pos (zero_lt_one.trans t) _).trans_le j)
    (sq_nonneg _)).le
  exact o.not_ge (j.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast size) _) nc))

theorem toll_unit (hp : 0 < P) (pl : P < 1) :
    tollUniform 1 M P ↔ M ≤ 1 := by
  refine ⟨?_,toll_one hp⟩
  rintro ⟨C,h⟩
  by_contra! q
  obtain ⟨d,z⟩ := exists_nat_gt (8*(max C 1)^2/(1-P))
  rw [div_lt_iff₀ (sub_pos.mpr pl)] at z
  have l : 1 ≤ d := by
    by_contra! t
    rw [show d=0 by omega,Nat.cast_zero,zero_mul] at z
    exact (show (0:ℝ) ≤ 8*(max C 1)^2 by positivity).not_gt z
  obtain ⟨k,u,_⟩ := cluster_sizes d (1-1) 0
  have j := spread_one_cost (cluster_shape l (by decide : 1-1 ≤ 0))
    u hp (le_max_right C 1)
    (phase_weaken (h d 0 l (by decide)) q (le_max_left _ _))
  rw [k] at j
  exact z.not_ge j

theorem toll_half_all (v : 1 ≤ a) :
    (tollFixed a M (1/2) ↔ M ≤ 2^a+1) ∧
      (tollUniform a M (1/2) ↔ M ≤ if a = 1 then 1 else 2) := by
  refine ⟨toll_half v,?_⟩
  split_ifs with t
  · subst a
    exact toll_unit (by norm_num) (by norm_num)
  exact toll_half_uniform (by omega)

end FormalResearch.Discrete.Paths.Fan
