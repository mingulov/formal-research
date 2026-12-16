import FormalResearch.Discrete.FanBothPriors

/-!
# When two fixed priors realize the global loss

The alphabet is finite, so a separate strict improvement on every
compatible relation implies one uniform strict improvement.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def BothPriors (D : Pattern 2 I E) (w β : Law V) (P C : ℝ) :=
  ∀ R : (Fin 2 → V) → Prop, Paths.density (sides w β) R = P →
    Atomic D (sides w β) R C

theorem finite_strict {X : Type} [Fintype X] (g : X → Prop) (h : X → ℝ → Prop)
    (m : ∀ i c b, h i c → c ≤ b → h i b)
    (t : ∀ i, g i → ∃ c : ℝ, c < C ∧ h i c) :
    ∃ c : ℝ, c < C ∧ ∀ i, g i → h i c := by
  suffices ∀ S : Finset X, ∃ c : ℝ, c < C ∧ ∀ i ∈ S, g i → h i c by
    obtain ⟨c,k,v⟩ := this univ
    exact ⟨c,k,fun i => v i (mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨C-1,by linarith,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨c,k,v⟩ := ih
    by_cases f : g i
    · obtain ⟨b,l,u⟩ := t i f
      refine ⟨max c b,max_lt k l,?_⟩
      intro j hj gj
      rcases mem_insert.mp hj with rfl|a
      · exact m _ _ _ u (le_max_right _ _)
      · exact m _ _ _ (v _ a gj) (le_max_left _ _)
    · refine ⟨c,k,?_⟩
      intro j hj gj
      rcases mem_insert.mp hj with rfl|a
      · exact False.elim (f gj)
      · exact v _ a gj

theorem both_extremal_iff (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (k : MixedControl J.card P u W A) :
    IsLeast {C : ℝ | BothPriors D w β P C} W⁻¹ ↔
      HasSubset w (universalShare P u) ∧ HasSubset β (P*u) := by
  rw [← two_degrees_iff hp pl k.1.le k.2.1.le]
  constructor
  · intro l
    by_contra v
    have t (R : (Fin 2 → V) → Prop) (e : Paths.density (sides w β) R = P) :
        ∃ c : ℝ, c < W⁻¹ ∧ Atomic D (sides w β) R c := by
      by_contra f
      apply v
      refine ⟨R,e,(mixed_extremal_iff r hd hp pl e k).mp ⟨mixed_cap r hd hp pl e k,?_⟩⟩
      exact fun _ h => le_of_not_gt fun j => f ⟨_,j,h⟩
    obtain ⟨c,m,h⟩ := finite_strict (fun R => Paths.density (sides w β) R = P)
      (fun R => Atomic D (sides w β) R) (fun _ _ _ x y => enlarge x y) t
    exact m.not_ge (l.2 h)
  rintro ⟨R,e,t⟩
  refine ⟨fun _ h => mixed_cap r hd hp pl h k,?_⟩
  exact fun _ v => ((mixed_extremal_iff r hd hp pl e k).mpr t).2 (v R e)

theorem fork_both (w β : Law V) :
    IsLeast {C : ℝ | BothPriors (biclique 1 2) w β (3/5) C} (27/25) ↔
      HasSubset w (1/2) ∧ HasSubset β (1/5) := by
  obtain ⟨U,J,r,h,d⟩ := biclique_spec (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  have t := both_extremal_iff (w:=w) (β:=β) r d.ge (by norm_num : (0:ℝ) < 3/5) (by norm_num)
    (show MixedControl J.card (3/5) (1/3) (25/27) (1/135) by rw [d]; exact mixed_fork)
  norm_num [universalShare] at t
  exact t

theorem fork_equality (e : Paths.density p R = 3/5) :
    IsLeast {C : ℝ | Atomic (biclique 1 2) p R C} (27/25) ↔ TwoDegrees p R (1/5) := by
  obtain ⟨U,J,r,h,d⟩ := biclique_spec (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  have t := mixed_extremal_iff r d.ge (by norm_num) (by norm_num) e
    (show MixedControl J.card (3/5) (1/3) (25/27) (1/135) by rw [d]; exact mixed_fork)
  norm_num at t
  exact t
end FormalResearch.Discrete.Paths.Fan
