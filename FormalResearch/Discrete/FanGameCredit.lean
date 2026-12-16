import FormalResearch.Discrete.FanGameSlices

/-!
# A frozen credit for late columns at the transition
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {s q : Law V} {B : V → Prop} {u : ℝ}

structure GameCredit (R : (Fin 2 → V) → Prop) (B : V → Prop) (u : ℝ) (f : V → ℝ) : Prop where
  floor : ∀ y, -1 ≤ f y
  mean : ∀ q : Law V, (∀ x, B x → brushRow R q x ≤ u) → q.av f ≤ 0

/-- The credit is fixed by the earlier law. It has nonpositive mean
simultaneously for every late law satisfying the indicated row bounds. -/
theorem game_credit (R : (Fin 2 → V) → Prop) (pl : P < 1)
    (k : P*u ≤ 2*P-1) (m : s.mass B ≤ P) :
    ∃ f : V → ℝ, GameCredit R B u f ∧
      ∀ y, brushCol R s y - f y < P ∨
        (0 ≤ f y ∧ 0 < gameSlice R (fun x => ¬B x) s y) := by
  rcases m.eq_or_lt with m|m
  · let f := fun y => (1/2:ℝ)*(gameSlice R B s y - u*P)
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro y
      unfold f
      linarith only [k,pl,(game_slice_bound R B s y).1]
    · intro q h
      unfold f
      rw [Law.av_scale,Law.av_sub,Law.av_const]
      have v := game_slice_mean h s
      rw [m] at v
      linarith only [v]
    intro y
    have a := (game_slice_bound R B s y).2.trans m.le
    have b := (game_slice_bound R (fun x => ¬B x) s y).2
    rw [mass_compl,m] at b
    rw [game_slice_split R B]
    unfold f
    rcases lt_or_ge (gameSlice R B s y) (u*P) with h|h
    · left; linarith only [k,h,b]
    rcases lt_or_ge 0 (gameSlice R (fun x => ¬B x) s y) with v|v
    · exact Or.inr ⟨by linarith only [h],v⟩
    left; linarith only [k,pl,a,v]
  refine ⟨fun _ => 0,⟨fun _ => by norm_num,fun q _ => (q.av_const 0).le⟩,?_⟩
  intro y
  rw [game_slice_split R B]
  rcases lt_or_ge 0 (gameSlice R (fun x => ¬B x) s y) with v|v
  · exact Or.inr ⟨le_rfl,v⟩
  left; linarith only [v,(game_slice_bound R B s y).2,m]

end FormalResearch.Discrete.Paths.Fan
