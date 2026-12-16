import FormalResearch.Discrete.FanRimNarrow

/-!
# Only one label can be near half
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

theorem rim_funded (r : RimBarrier R v q M u τ α) (y : V) :
    α*τ ≤ q.p y := (rim_error r).2.2.2.2.2.trans (rim_floor r y)

theorem rim_unique (r : RimBarrier R v q M u τ α)
    (t : 1/2-τ ≤ brushCol R v y) (s : 1/2-τ ≤ brushCol R v z) : y=z := by
  by_contra d
  let B := fun x => R (sides x y) ∨ R (sides x z)
  have b : ∀ x, B x → α ≤ v.p x → brushRow R q x < u := by
    intro x a p
    by_contra! m
    rcases a with g|g
    · exact t.not_gt (rim_cold r m p (rim_funded r y) g)
    exact s.not_gt (rim_cold r m p (rim_funded r z) g)
  have i (x) (g : R (sides x y)) (l : R (sides x z)) : v.p x < α := by
    by_contra! k
    have a : q.p y + q.p z ≤ brushRow R q x := by
      rw [gauge_pair_mass q d]
      apply q.mass_le
      rintro _ (rfl|rfl)
      · exact g
      exact l
    linarith only [a,b x (Or.inl g) k,rim_floor r y,rim_floor r z]
  have c : brushCol R v y + brushCol R v z ≤ v.mass B + v.mass (fun x => v.p x < α) := by
    unfold brushCol Law.mass
    rw [← Law.av_add,← Law.av_add]
    apply v.av_le
    intro x
    unfold brushMark B
    by_cases g : R (sides x y)
    · by_cases l : R (sides x z)
      · simp [g,l,i x g l]
      simp [g,l]
      split_ifs <;> norm_num
    by_cases l : R (sides x z) <;> simp [g,l] <;> split_ifs <;> norm_num
  linarith only [c,t,s,r.small,rim_light r b,cusp_rare r.size v r.cost.le,
    (rim_error r).2.2.2.1,r.cap]

end FormalResearch.Discrete.Paths.Fan
