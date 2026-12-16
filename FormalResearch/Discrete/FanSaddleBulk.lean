import FormalResearch.Discrete.FanSaddleWall

/-!
# The macro part of the union of high neighborhoods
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
variable {u t τ σ ρ ε s x g : ℝ}

def saddleBulk (R : (Fin 2 → V) → Prop) (v q : Law V) (α τ : ℝ) :=
  fun x => rimLive R v q (α*τ) x ∧ α ≤ v.p x

theorem saddle_bad (r : SaddleWall R v q M u P Q τ α ε) (x : V)
    (b : saddleBulk R v q α τ x) : brushRow R q x < P := by
  obtain ⟨⟨y,⟨n,a⟩,l⟩,p⟩ := b
  exact lt_of_not_ge fun t => r.deny (.inl ⟨x,y,l,p,n,.inr ⟨t,a⟩⟩)

theorem saddle_bulk (r : SaddleWall R v q M u P Q τ α ε)
    (e : h=v.mass (rimLive R v q (α*τ))) :
    q.av (gameSlice R (saddleBulk R v q α τ) v) ≤ P*h ∧ h ≤ 3/4 := by
  let B := saddleBulk R v q α τ
  have f : q.av (gameSlice R B v) ≤ P*v.mass B :=
    game_slice_mean (fun x b => (saddle_bad r x b).le) v
  have d : v.mass B ≤ h := by rw [e];exact v.mass_le fun _ t => t.1
  refine ⟨f.trans (mul_le_mul_of_nonneg_left d (r.pos.trans_le r.lo).le),?_⟩
  have t : q.av (brushCol R v) ≤ q.av (fun y => gameSlice R B v y + (1-v.mass B)) := by
    apply q.av_le
    intro y
    rw [game_slice_split R B]
    apply add_le_add le_rfl
    rw [← mass_compl]
    exact (game_slice_bound _ _ _ _).2
  rw [r.col,Law.av_add,Law.av_const] at t
  have j : h ≤ v.mass B + v.mass (fun x => v.p x < α) := by
    rw [e]
    unfold Law.mass
    rw [← Law.av_add]
    apply v.av_le
    intro x
    by_cases n : rimLive R v q (α*τ) x
    · rw [if_pos n]
      rcases lt_or_ge (v.p x) α with a|a
      · rw [if_pos a]
        split_ifs <;> norm_num
      rw [if_pos (show B x from ⟨n,a⟩),if_neg a.not_gt]
      norm_num
    rw [if_neg n]
    split_ifs <;> norm_num
  linarith only [t,j,f,cusp_rare r.size v r.cost.le,(saddle_error r).2.2.2.1,
    r.cap,mul_le_mul_of_nonneg_right (by linarith only [r.pos,r.mid,r.hi,r.cap] :
      P ≤ 1/4) (v.mass_nonneg B)]

theorem saddle_cover (r : SaddleWall R v q M u P Q τ α ε)
    (e : rimHigh R v q (α*τ) y) :
    brushCol R v y ≤ gameSlice R (saddleBulk R v q α τ) v y + M*α := by
  rw [game_slice_split R (saddleBulk R v q α τ)]
  refine add_le_add le_rfl (le_trans ?_ (cusp_rare r.size v r.cost.le))
  apply v.mass_le
  rintro x ⟨h,l⟩
  exact lt_of_not_ge fun n => h ⟨⟨y,e,l⟩,n⟩

end FormalResearch.Discrete.Paths.Fan
