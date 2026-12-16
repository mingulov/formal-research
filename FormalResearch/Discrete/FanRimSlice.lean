import FormalResearch.Discrete.FanRimStart

/-!
# A linear estimate from low-degree macro rows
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

theorem rim_slice (r : RimBarrier R v q M u τ α)
    (f : ∀ x, B x → α ≤ v.p x → brushRow R q x < u) :
    q.av (gameSlice R B v) ≤ u*v.mass B + M*α := by
  let C := fun x => B x ∧ α ≤ v.p x
  have j : q.av (gameSlice R B v) ≤ q.av (fun y =>
      gameSlice R C v y + v.mass (fun x => v.p x < α)) := by
    apply q.av_le
    intro y
    unfold gameSlice Law.mass
    rw [← Law.av_add]
    apply v.av_le
    intro x
    by_cases h : B x ∧ R (sides x y)
    · rcases lt_or_ge (v.p x) α with t|t
      · rw [if_pos h,if_pos t]
        split_ifs <;> norm_num
      have i : C x ∧ R (sides x y) := ⟨⟨h.1,t⟩,h.2⟩
      rw [if_pos h,if_pos i,if_neg t.not_gt]
      norm_num
    rw [if_neg h]
    split_ifs <;> norm_num
  rw [Law.av_add,Law.av_const] at j
  have h := game_slice_mean (B:=C) (fun x a => (f x a.1 a.2).le) v
  have d := v.mass_le (A:=C) (B:=B) (fun _ a => a.1)
  exact j.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left d r.pos.le))
    (cusp_rare r.size v r.cost.le))

theorem rim_light (r : RimBarrier R v q M u τ α)
    (f : ∀ x, B x → α ≤ v.p x → brushRow R q x < u) :
    v.mass B ≤ 3/4 := by
  have j : q.av (brushCol R v) ≤ q.av (fun y =>
      gameSlice R B v y + (1-v.mass B)) := by
    apply q.av_le
    intro y
    rw [game_slice_split R B]
    apply add_le_add le_rfl
    rw [← mass_compl]
    exact (game_slice_bound _ _ _ _).2
  rw [r.col,Law.av_add,Law.av_const] at j
  linarith only [j,rim_slice r f,mul_le_mul_of_nonneg_right r.cap (v.mass_nonneg B),
    (rim_error r).2.2.2.1,r.cap]

theorem rim_bad (r : RimBarrier R v q M u τ α) (x : V)
    (h : rimLive R v q (α*τ) x) (p : α ≤ v.p x) :
    brushRow R q x < u := by
  obtain ⟨y,⟨n,a⟩,l⟩ := h
  by_contra! b
  linarith only [rim_cold r b p n l,a,r.gap]

end FormalResearch.Discrete.Paths.Fan
