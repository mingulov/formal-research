import FormalResearch.Discrete.FanBridgeSparse

/-!
# Exact price of one more incidence between two unit components
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_upper (r : Brush A U i a b) :
    Universal A (loss U.card) := by
  intro V _ p R hp
  rcases (Law.mass_one (block p) R).eq_or_lt with h|h
  · exact enlarge (full_atomic A h) (loss_ge r.size)
  rcases le_total (retained U.card) ((Paths.density p R)^(U.card-1)) with g|g
  · exact brush_build r hp rfl (fun _ _ => zero_le_one)
      ((pow_pos hp _).trans_le (brush_tree r.size hp rfl))
      (brush_dense_offer r.size hp h.le rfl g)
  obtain ⟨w,c⟩ := brush_budget r.size hp h rfl g
  exact brush_build r hp rfl (brush_tilt_nonneg hp _ _ _) w
    (brush_sparse_offer r.size hp h.le rfl c)

/-- No independence restriction on the witnessing law. The same constant works
for arbitrary finite alphabets, arbitrary relations and nonuniform priors. -/
theorem brush_exact (r : Brush A U i a b) :
    Universal A C ↔ loss U.card ≤ C := by
  refine ⟨brush_lower r,?_⟩
  intro h V _ p R hp
  exact enlarge (brush_upper r p R hp) h

/-- Removing the single incidence indexed by some 0 takes the threshold to 1.
The full pattern has just one fork, two core rows, and two fork incidences. -/
theorem one_incidence (m : ℕ) :
    (∀ C : ℝ, Universal (separateBrush m) C ↔ 1 ≤ C) ∧
    (∀ C : ℝ, Universal (joinedBrush m) C ↔ loss (m+2) ≤ C) ∧
    (forks (joinedBrush m)).card = 1 ∧ (core (joinedBrush m)).card = 2 ∧
    incidences (joinedBrush m) = 2 := by
  obtain ⟨f,c,d⟩ := brush_shape (joined_brush m)
  refine ⟨?_,?_,by simp [f],by simp [c],d⟩
  · intro C
    refine ⟨universal_ge,?_⟩
    intro h V _ p R hp
    exact enlarge (separated_unit m p R hp) h
  intro C
  simpa only [card_univ,Fintype.card_fin] using brush_exact (C:=C) (joined_brush m)

theorem incidence_asymptotic :
    ∃ L : ℕ → ℝ, (∀ m C, Universal (joinedBrush m) C ↔ L m ≤ C) ∧
      (∀ m C, Universal (separateBrush m) C ↔ 1 ≤ C) ∧
      Tendsto (fun m : ℕ => L m * log (↑(m+2:ℕ)) / ↑(m+2:ℕ)) atTop (𝓝 1) :=
  ⟨fun m => loss (m+2),fun m => (one_incidence m).2.1,fun m => (one_incidence m).1,
    growth.comp (tendsto_add_atTop_nat 2)⟩

end FormalResearch.Discrete.Paths.Fan
