import FormalResearch.Discrete.FanSlatePair

/-!
# Deficits and bridges when the peak weight is small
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

theorem slate_debt (r : Slate R v q M a b s y) (d : z ≠ y) :
    0 < 1/2-brushCol R v z ∧
    1/2-brushCol R v z ≤ rimK M*(q.p y*(brushCol R v y-1/2)) ∧
    4*(1/2-brushCol R v z) ≤ brushCol R v y-1/2 := by
  have j := sub_pos.mpr (slate_unique r d)
  obtain ⟨t,_,_,g,_,u⟩ := gauge_debt r.size r.col (slate_weight r d) rfl j
  have h : t=y := by
    by_contra n
    exact (slate_unique r n).not_ge g.le
  subst t
  refine ⟨j,u,?_⟩
  have k := mul_le_mul_of_nonneg_right (slate_tiny r r.peak) (sub_nonneg.mpr r.peak)
  unfold rimK at k
  linarith only [k,u]

theorem slate_row (r : Slate R v q M a b s y) :
    ∃ x z, z ≠ y ∧ R (sides x z) ∧ (1/2)^a ≤ brushRow R q x ∧ 1/(4*M) ≤ v.p x := by
  obtain ⟨x,l,f⟩ := cusp_macro r.size (slate_cap r.cap).2.1 r.row (by positivity) r.width
  have h : ∃ z, z ≠ y ∧ R (sides x z) := by
    by_contra! k
    apply (r.low y).not_ge
    refine l.trans ?_
    rw [← Law.mass_single]
    apply q.mass_le
    intro t g
    exact Classical.byContradiction (fun a => k t a g)
  obtain ⟨z,n,o⟩ := h
  exact ⟨x,z,n,o,l,f⟩

theorem slate_bridge (r : Slate R v q M a b s y) (d : z ≠ y) :
    ∃ x, R (sides x y) ∧ R (sides x z) ∧
      brushCol R v y-1/2 ≤ 2*M*v.p x := by
  have a := spread_overlap v (fun x => R (sides x y)) (fun x => R (sides x z))
  obtain ⟨u,_,w⟩ := slate_debt r d
  change brushCol R v y + brushCol R v z-1 ≤ _ at a
  have p := (show 0 < brushCol R v y + brushCol R v z-1 by linarith only [u,w]).trans_le a
  obtain ⟨x,⟨g,k⟩,l⟩ := spread_max r.size p
  exact ⟨x,g,k,by linarith only [a,w,l,u]⟩

end FormalResearch.Discrete.Paths.Fan
