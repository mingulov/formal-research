import FormalResearch.Discrete.FanClonePair

/-!
# Rational witnesses at every rational density below the switch

The available slack and the width of the moving slots are strict
conditions. Choose rational parameters inside them; do not round
a relation whose density would then change.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}


theorem rational_room (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    ∃ t : ℚ, Room d P t (universalShare P t) := by
  obtain ⟨q,n,l,a,b,_,v⟩ := room_exists hd hp pl f
  have y := (share_factors hp pl l.le).1.ne'
  have c : ContinuousAt (universalShare P) q := by
    unfold universalShare
    fun_prop (disch := assumption)
  have e : ∀ᶠ z : ℝ in 𝓝 q, Room d P z (universalShare P z) := by
    have e₁ : ∀ᶠ z : ℝ in 𝓝 q, 0 < z := continuousAt_const.eventually_lt continuousAt_id n
    have e₂ : ∀ᶠ z : ℝ in 𝓝 q, z < 1 := continuousAt_id.eventually_lt continuousAt_const l
    have e₃ : ∀ᶠ z : ℝ in 𝓝 q, 0 < universalShare P z := continuousAt_const.eventually_lt c a
    have e₄ : ∀ᶠ z : ℝ in 𝓝 q, P < 1-universalShare P z :=
      continuousAt_const.eventually_lt (continuousAt_const.sub c) b
    have e₅ : ∀ᶠ z : ℝ in 𝓝 q, universalShare P z + P*z^d < P :=
      (c.add (continuousAt_const.mul (continuousAt_id.pow d))).eventually_lt continuousAt_const v
    filter_upwards [e₁,e₂,e₃,e₄,e₅] with z h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,(share_spec hp pl h₁.le h₂.le).2.2,h₅⟩
  obtain ⟨ε,n,v⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨r,h⟩ := exists_rat_near q n
  exact ⟨r,v (by rw [dist_comm,Real.dist_eq]; exact h)⟩

omit [DecidableEq I] in
theorem rational_margin {m : I → ℕ} (hp : 0 < P) (hi : 2 ≤ m i) (r : Room (m i) P q a) :
    ∃ τ : ℚ, MarginRoom P a τ ∧
      ∀ j, 2 ≤ m j → a + P*q^(m j) < P → MarginSpare (m j) P q a τ := by
  obtain ⟨t,g,b⟩ := margin_choice hp hi r
  obtain ⟨x,n,l⟩ := exists_rat_btwn g.2.2.1
  refine ⟨x,⟨hp,g.2.1,n,by linarith only [l,g.2.2.2]⟩,?_⟩
  intro j hj v
  exact (mul_le_mul_of_nonneg_right (by linarith : 2*(x:ℝ) ≤ 2*t)
    (Nat.cast_nonneg (m j))).trans (b j hj v)

theorem rational_slots (bp : 0 < b) (bl : b < 1) : ∃ u : ℚ, SlotRoom b u := by
  obtain ⟨v,n,k,l⟩ := slots_exist bp bl
  obtain ⟨u,n,h⟩ := exists_rat_btwn n
  exact ⟨u,n,by linarith only [h,k],by linarith only [h,l]⟩
end FormalResearch.Discrete.Paths.Fan
