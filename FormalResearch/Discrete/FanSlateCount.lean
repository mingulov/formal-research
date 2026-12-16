import FormalResearch.Discrete.FanSlateCross

/-!
# A double crossing with strength proportional to the peak excess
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

theorem slate_collision (r : Slate R v q M a b s y)
    (o : ¬slateOpen R v q M a y) :
    ∃ z w x, z ≠ y ∧ w ≠ y ∧ z ≠ w ∧
      R (sides x y) ∧ R (sides x z) ∧ R (sides x w) ∧
      brushCol R v y-1/2 ≤ 2*M*v.p x := by
  by_contra! l
  have p : 0 < brushCol R v y := by linarith only [r.peak]
  obtain ⟨x,g,t⟩ := spread_max (q:=v) (X:=fun x => R (sides x y)) r.size p
  change brushCol R v y ≤ M*v.p x at t
  have m := (slate_cap r.cap).2.1
  have j : 1/(4*M) ≤ v.p x :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [t,r.peak])
  have a' (z) : ∃ i, R (sides i y) ∧
      (z=y → 1/(4*M) ≤ v.p i) ∧
      (z≠y → R (sides i z) ∧ brushCol R v y-1/2 ≤ 2*M*v.p i) := by
    by_cases d : z=y
    · exact ⟨x,g,fun _ => j,fun c => (c d).elim⟩
    obtain ⟨i,h,k,b'⟩ := slate_bridge r d
    exact ⟨i,h,fun c => (d c).elim,fun _ => ⟨k,b'⟩⟩
  choose F H B U using a'
  have inj : Function.Injective F := by
    intro z w h
    by_cases d : z=y
    · by_contra n
      have f : w≠y := by rintro rfl;exact n d
      exact (slate_hidden r o f (H w) (U w f).1).not_ge (h ▸ B z d)
    by_cases f : w=y
    · exact ((slate_hidden r o d (H z) (U z d).1).not_ge (h.symm ▸ B w f)).elim
    by_contra n
    exact (l z w (F z) d f n (H z) (U z d).1 (h.symm ▸ (U w f).1)).not_ge (U z d).2
  obtain ⟨i,_,_,_,l',k⟩ := slate_row r
  obtain ⟨t,rfl⟩ := Finite.surjective_of_injective inj i
  exact o ⟨F t,H t,l',k⟩

theorem slate_shared (r : Slate R v q M a b s y)
    (o : ¬slateOpen R v q M a y) :
    ∃ X Y : V → Prop, (1/2)^a ≤ q.mass Y ∧ 1/4 ≤ v.mass X ∧
      (∀ x, X x → permitFibre R Y x) ∧
      brushCol R v y-1/2 ≤ 2*M*v.mass (fun x => X x ∧ R (sides x y)) := by
  obtain ⟨z,w,x,d,f,h,g,i,j,t⟩ := slate_collision r o
  refine ⟨(fun x => R (sides x z) ∧ R (sides x w)),(fun k => k=z ∨ k=w),
    (slate_pair r.size (by positivity) r.unit r.low h).trans_eq (gauge_pair_mass _ h),
    slate_common r o d f,?_,?_⟩
  · rintro _ p _ (rfl|rfl)
    · exact p.1
    exact p.2
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Law.mass_single]
  apply v.mass_le
  rintro _ rfl
  exact ⟨⟨i,j⟩,g⟩

end FormalResearch.Discrete.Paths.Fan
