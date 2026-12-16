import FormalResearch.Discrete.FanRidgeHeight

/-!
# The larger support threshold charges a crossing once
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

theorem ridge_large (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : h = v.mass (rimLive R v q (α*τ))) (l : rimLarge q Q z) :
    brushCol R v z ≤ 1-h+M*(α*τ) := by
  rcases lt_or_ge (brushCol R v z) (1/4) with j|j
  · linarith only [j,(ridge_height r e).2,mul_pos (ridge_error r).2.1 r.gap]
  let X := fun x => R (sides x z)
  let B := rimLive R v q (α*τ)
  let F := fun y x => rimHigh R v q (α*τ) y ∧ X x ∧ R (sides x y)
  have o : ∀ y, v.mass (F y) ≤ α*τ := by
    intro y
    by_cases f : rimHigh R v q (α*τ) y
    · refine le_trans (v.mass_le (B:=fun x => X x ∧ R (sides x y)) (fun _ b => b.2)) ?_
      exact le_of_not_gt (fun d => r.deny (.inr ⟨(fun w => w=z),X,y,
        (by rw [Law.mass_single];exact l),j,(fun _ a w o => (show w=z from o).symm ▸ a),
        f,d.le⟩))
    rw [v.mass_empty (fun x a => f a.1)]
    exact (mul_pos r.cost r.gap).le
  have n : v.mass (fun x => X x ∧ B x) ≤ v.mass (fun x => ∃ y, F y x) := by
    apply v.mass_le
    rintro x ⟨a,y,b,k⟩
    exact ⟨y,b,a,k⟩
  have w := (spread_overlap v X B).trans (n.trans (cusp_union v F o))
  change brushCol R v z + v.mass (rimLive R v q (α*τ)) - 1 ≤ _ at w
  linarith only [e,w,mul_le_mul_of_nonneg_right
    (by exact_mod_cast r.size : (Fintype.card V:ℝ) ≤ M) (mul_pos r.cost r.gap).le]

end FormalResearch.Discrete.Paths.Fan
