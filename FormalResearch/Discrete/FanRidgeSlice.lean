import FormalResearch.Discrete.FanRidgeStart

/-!
# High neighborhoods pay only the smaller incident budget
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem ridge_slice (r : RidgeBarrier R v q M u P Q τ α ε)
    (f : ∀ x, B x → α ≤ v.p x → brushRow R q x < P) :
    q.av (gameSlice R B v) ≤ P*v.mass B + M*α := by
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
  exact j.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left d (r.pos.trans_le r.lo).le))
    (cusp_rare r.size v r.cost.le))

theorem ridge_light (r : RidgeBarrier R v q M u P Q τ α ε)
    (f : ∀ x, B x → α ≤ v.p x → brushRow R q x < P) :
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
  linarith only [j,ridge_slice r f,mul_le_mul_of_nonneg_right
    (by linarith only [r.pos,r.mid,r.hi,r.cap] : P ≤ 1/4) (v.mass_nonneg B),
    (ridge_error r).2.2.2.1,r.cap]

theorem ridge_bad (r : RidgeBarrier R v q M u P Q τ α ε) (x : V)
    (h : rimLive R v q (α*τ) x) (p : α ≤ v.p x) :
    brushRow R q x < P := by
  obtain ⟨y,⟨n,a⟩,l⟩ := h
  exact lt_of_not_ge fun b => r.deny (.inl ⟨x,y,l,p,n,.inr ⟨b,a⟩⟩)

end FormalResearch.Discrete.Paths.Fan
