import FormalResearch.Discrete.FanGameCompact

/-!
# A margin for every relation under one alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {B : V → Prop} {u : ℝ} {M : ℕ}

theorem game_relabel {T : Type} [Fintype T] (e : V ≃ T)
    (h : ∀ R : (Fin 2 → T) → Prop, ∀ B : T → Prop, gameMargin R B P u δ)
    (R : (Fin 2 → V) → Prop) (B : V → Prop) : gameMargin R B P u δ := by
  let A := fun z => R (e.symm ∘ z)
  let D := fun x => B (e.symm x)
  have edge (x y : V) : A (sides (e x) (e y)) = R (sides x y) := by
    unfold A
    congr 1
    funext i
    by_cases b : i = 0 <;> simp [sides,b]
  intro s m
  obtain ⟨f,c,z⟩ := h A D (s.map e) (by simpa [Law.mass_map,D] using m)
  refine ⟨f ∘ e,⟨fun y => c.floor (e y),?_⟩,?_⟩
  · intro q w
    rw [show (f ∘ e) = fun x => f (e x) by rfl,← Law.av_map]
    apply c.mean
    intro t g
    obtain ⟨x,rfl⟩ := e.surjective t
    have a : B x := by simpa [D] using g
    unfold brushRow
    rw [Law.av_map]
    simp only [brushMark,edge]
    exact w x a
  intro y j
  have l : brushCol A (s.map e) (e y) = brushCol R s y := by
    unfold brushCol
    rw [Law.av_map]
    simp only [brushMark,edge]
  have t := z (e y) (by rw [l]; exact j)
  refine ⟨t.1,?_⟩
  simpa only [gameSlice,Law.mass_map,edge,D,Equiv.symm_apply_apply] using t.2

theorem game_uniform (M : ℕ) (pl : P < 1) (k : P*u ≤ 2*P-1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type} [Fintype V], Fintype.card V ≤ M →
      ∀ R : (Fin 2 → V) → Prop, ∀ B : V → Prop, gameMargin R B P u δ := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ m : Fin (M+1),
      ∀ R : (Fin 2 → Fin m.val) → Prop, ∀ B : Fin m.val → Prop,
        gameMargin R B P u (1/((n:ℝ)+1)) := by
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro R
    exact eventually_all.mpr (game_margin pl k R)
  obtain ⟨n,q⟩ := a.exists
  refine ⟨1/((n:ℝ)+1),by positivity,?_⟩
  intro V _ size R B
  exact game_relabel (Fintype.equivFin V) (q ⟨_,Nat.lt_succ_of_le size⟩) R B

end FormalResearch.Discrete.Paths.Fan
