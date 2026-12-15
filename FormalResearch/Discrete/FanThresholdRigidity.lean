import FormalResearch.Discrete.FanClippedSwitch

/-!
# Rigidity on the full mixed-price regime

The exact binary formula identifies the active envelope throughout
the price regime, including the switch. Transfer its stability
and rigidity to arbitrary finite targets.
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


variable {v y₀ τ : ℝ}


theorem full_envelope (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (f : FullMixed d P) (qn : 0 ≤ q) (ql : q ≤ 1) :
    orValue d P q = min 1 (mixedBranch d P q) := by
  obtain ⟨U,J,r,h,s⟩ := biclique_spec le_rfl hd
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  obtain ⟨an,al,k⟩ := share_spec hp pl qn ql
  let α := coin (universalShare P q) an al
  let β := coin (P*q) (mul_nonneg hp.le qn) ((mul_le_of_le_one_right hp.le ql).trans pl.le)
  have e : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact k
  obtain ⟨g,b⟩ := single_star_forest r
  have t (C : ℝ) : (orValue d P q)⁻¹ ≤ C ↔ (min 1 (mixedBranch d P q))⁻¹ ≤ C := by
    have m := forest_binary_iff (C:=C) g hp pl (show q ∈ Set.Icc (0:ℝ) 1 from ⟨qn,ql⟩)
      rfl rfl e
    rw [b,s,clipped_exact r (by omega) hp pl (by rwa [s]) e,row_binary hp pl qn ql _ e rfl,s] at m
    exact m.symm
  exact inv_injective (le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl))

theorem full_control (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (f : FullMixed d P) (t : MixedContact d P u) :
    MixedControl d P u (1-mixedGap d P u) (mixedGap d P u) := by
  obtain ⟨e,n,l⟩ := mixed_attains hd hp pl t
  refine ⟨t.1,t.2.1,sub_pos.mpr l,n,e,?_⟩
  rintro q ⟨qn,ql⟩
  rw [full_envelope hd hp pl f qn ql]
  refine le_min ?_ (mixed_quadratic hd hp pl t qn ql)
  have m : (q-u)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (by linarith [t.2.1] : 0 ≤ 1+(q-u))
      (by linarith [t.1] : 0 ≤ 1-(q-u))]
  linarith only [mul_le_of_le_one_right n.le m]

theorem threshold_rigidity (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (f : FullMixed J.card P) (t : MixedContact J.card P u) :
    let g := mixedGap J.card P u
    IsLeast {C : ℝ | AtDensity D P C} (1-g)⁻¹ ∧
    (∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
      (e : Paths.density p R = P),
      Atomic D p R (1-g+g*rejectionDeviation pl e u)⁻¹ ∧
      (IsLeast {C : ℝ | Atomic D p R C} (1-g)⁻¹ ↔ TwoDegrees p R (P*u))) ∧
    ∀ (V : Type) [Fintype V] (w β : Law V),
      IsLeast {C : ℝ | BothPriors D w β P C} (1-g)⁻¹ ↔
        HasSubset w (universalShare P u) ∧ HasSubset β (P*u) := by
  have k := full_control hd hp pl f t
  exact ⟨mixed_price r hd hp pl k,fun _ _ _ _ e =>
    ⟨atomic_stable r hd hp pl e k,mixed_extremal_iff r hd hp pl e k⟩,
    fun _ _ _ _ => both_extremal_iff r hd hp pl k⟩
end FormalResearch.Discrete.Paths.Fan
