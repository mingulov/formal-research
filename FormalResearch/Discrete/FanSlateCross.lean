import FormalResearch.Discrete.FanSlateDebt

/-!
# A hidden peak forces large common neighborhoods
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

def slateOpen (R : (Fin 2 → V) → Prop) (v q : Law V) (M a : ℕ) (y : V) :=
  ∃ x, R (sides x y) ∧ (1/2)^a ≤ brushRow R q x ∧ 1/(4*M) ≤ v.p x

theorem slate_hidden (r : Slate R v q M a b s y)
    (o : ¬slateOpen R v q M a y) (d : z ≠ y)
    {x : V} (g : R (sides x y)) (h : R (sides x z)) :
    v.p x < 1/(4*M) := by
  by_contra! j
  apply o
  refine ⟨x,g,?_,j⟩
  apply (slate_pair r.size (by positivity) r.unit r.low d).trans
  rw [gauge_pair_mass _ d]
  exact q.mass_le (by rintro i (rfl|rfl);exact h;exact g)

theorem slate_common (r : Slate R v q M a b s y)
    (o : ¬slateOpen R v q M a y) (d : z ≠ y) (f : w ≠ y) :
    1/4 ≤ v.mass (fun x => R (sides x z) ∧ R (sides x w)) := by
  let α : ℝ := 1/(4*M)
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
      · have n := slate_hidden r o d g l
        change v.p x < α at n
        by_cases k : R (sides x w) <;> norm_num [brushMark,g,l,k,n]
      by_cases k : R (sides x w)
      · have n := slate_hidden r o f g k
        change v.p x < α at n
        simp [brushMark,g,l,k,n]
      simp [brushMark,g,l,k]
      split_ifs <;> norm_num
    by_cases l : R (sides x z) <;> by_cases k : R (sides x w) <;>
      simp [brushMark,g,l,k] <;> split_ifs <;> norm_num
  have m := (slate_cap r.cap).2.1
  have n : M*α=(1:ℝ)/4 := by unfold α;field_simp
  have l := cusp_rare r.size v (by unfold α;positivity : 0 ≤ α)
  linarith only [t,n,l,(slate_debt r d).2.2,(slate_debt r f).2.2,r.peak]

end FormalResearch.Discrete.Paths.Fan
