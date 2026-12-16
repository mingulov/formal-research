import FormalResearch.Discrete.FanPhaseEvent

/-!
# Charging a trimmed mixed grid but all the original later prices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {q w : Law (Fin 3)}
    {ν : Law (Assignment 2 I (FiniteLetter m))}

omit [DecidableEq I] in
theorem phase_price (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U) :
    Paths.price (paths A) (sides S J) = U.card*J.card+S.card := by
  obtain ⟨j,hj⟩ := ne
  have g : ∀ i ∈ S, paths A 1 i = 1 := fun i hi => active_price
    (show i ∈ parents A j by rw [r j hj]; exact s hi)
  rw [Paths.price,Fin.sum_univ_two]
  change (∑ j ∈ J, paths A 0 j) + (∑ i ∈ S, paths A 1 i) = _
  rw [repeat_right r,sum_congr rfl g]
  simp

theorem phase_compare (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U)
    (hp : 0 < P) (z : overlapPins A (sides (finiteSplit m q) (finiteSplit m w)) ν P C)
    (f : FiniteTable m) (B : ℕ → Prop) :
    ν.mass (phaseEvent f S J B) ≤ C*phaseCharge f w S J
      (q.mass (fun r => r ≠ 1)) P B/P^(U.card*J.card) := by
  have y := event_compare ν (Paths.prior (sides (finiteSplit m q) (finiteSplit m w)))
    (sides S J) (z _) (phaseEvent f S J B) (fun _ _ g => phase_local g)
  rw [phase_price r ne s,phase_prior,pow_add] at y
  rw [phaseCharge,div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_div]
  rw [le_div_iff₀ (by positivity)]
  linarith only [y]

omit [NeZero m] in
theorem phase_split (f : FiniteTable m) (S J : Finset I)
    (ν : Law (Assignment 2 I (FiniteLetter m))) :
    ν.mass (finiteHit f S J) ≤ ν.mass (phaseEvent f ∅ J (· ≤ 1)) +
      ν.mass (phaseEvent f S J (2 ≤ ·)) := by
  rw [Law.mass,Law.mass,Law.mass,← Law.av_add]
  apply Law.av_le
  intro z
  by_cases h : finiteHit f S J z
  · rw [if_pos h]
    rcases le_or_gt (phaseLabels J (z 0)) 1 with a|a
    · have b : phaseEvent f ∅ J (· ≤ 1) z := ⟨⟨h.1,by simp⟩,a⟩
      rw [if_pos b]; split <;> norm_num
    have b : phaseEvent f S J (2 ≤ ·) z := ⟨h,a⟩
    rw [if_pos b]; split <;> norm_num
  rw [if_neg h]; split_ifs <;> norm_num

end FormalResearch.Discrete.Paths.Fan
