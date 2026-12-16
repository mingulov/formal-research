import FormalResearch.Discrete.FanRidgePair

/-!
# Low pairs share a bulk neighborhood but not a significant bridge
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

theorem ridge_low_pair (r : RidgeBarrier R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) (f : w ≠ y) (o : z ≠ w) :
    1/4 ≤ v.mass (fun x => R (sides x z) ∧ R (sides x w)) := by
  have t : brushCol R v y + brushCol R v z + brushCol R v w ≤
      1+v.mass (fun x => R (sides x z) ∧ R (sides x w)) +
      v.mass (fun x => v.p x < α) := by
    unfold brushCol Law.mass
    conv_rhs => lhs; lhs; rw [← v.av_const 1]
    rw [← Law.av_add,← Law.av_add,← Law.av_add,← Law.av_add]
    apply v.av_le
    intro x
    by_cases g : R (sides x y)
    · by_cases l : R (sides x z)
      · have n := ridge_tiny r e d g l
        by_cases k : R (sides x w) <;> norm_num [brushMark,g,l,k,n]
      by_cases k : R (sides x w)
      · have n := ridge_tiny r e f g k
        simp [brushMark,g,l,k,n]
      simp [brushMark,g,l,k]
      split_ifs <;> norm_num
    by_cases l : R (sides x z) <;> by_cases k : R (sides x w) <;>
      simp [brushMark,g,l,k] <;> split_ifs <;> norm_num
  linarith only [t,ridge_three r e d f o,cusp_rare r.size v r.cost.le,
    (ridge_error r).2.2.2.1,r.cap]

theorem ridge_collision (r : RidgeBarrier R v q M u P Q τ α ε)
    (s : ((M:ℝ)-1)*Q ≤ 1) (e : 1/2 ≤ brushCol R v y)
    (d : z ≠ y) (f : w ≠ y) {x : V} (a : α*τ ≤ v.p x)
    (b : R (sides x y)) (c : R (sides x z)) (l : R (sides x w)) : z=w := by
  by_contra o
  apply r.deny
  right
  refine ⟨(fun i => i=z ∨ i=w),(fun x => R (sides x z) ∧ R (sides x w)),y,
    (ridge_pair_size r s o).trans_eq (gauge_pair_mass _ o),
    ridge_low_pair r e d f o,?_,(ridge_height_at r e).1,?_⟩
  · rintro x k i (rfl|rfl)
    · exact k.1
    exact k.2
  apply le_trans a
  rw [← Law.mass_single]
  apply v.mass_le
  rintro _ rfl
  exact ⟨⟨c,l⟩,b⟩

end FormalResearch.Discrete.Paths.Fan
