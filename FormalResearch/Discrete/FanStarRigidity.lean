import FormalResearch.Discrete.FanStarVariance

/-!
# Sharp instances of the mixed-pin bound

There is no nesting requirement on low rows: their degrees alone
determine extremality. Null rows play no role.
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


theorem atomic_stable (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (k : MixedControl J.card P u W A) :
    Atomic D p R (W+A*rejectionDeviation pl e u)⁻¹ := by
  have v := add_pos_of_pos_of_nonneg k.2.2.1
    (mul_nonneg k.2.2.2.1.le (deviation_nonneg pl e u))
  exact enlarge (star_rejected r hd hp pl e)
    ((inv_le_inv₀ (floor_pos hp pl e _) v).mpr (mixed_stability hp pl e k))

theorem mixed_cap (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (k : MixedControl J.card P u W A) :
    Atomic D p R W⁻¹ := by
  have g : W ≤ W+A*rejectionDeviation pl e u :=
    le_add_of_nonneg_right (mul_nonneg k.2.2.2.1.le (deviation_nonneg pl e u))
  exact enlarge (atomic_stable r hd hp pl e k) ((inv_le_inv₀ (k.2.2.1.trans_le g) k.2.2.1).mpr g)

theorem mixed_extremal_iff (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (k : MixedControl J.card P u W A) :
    IsLeast {C : ℝ | Atomic D p R C} W⁻¹ ↔ TwoDegrees p R (P*u) := by
  constructor
  · intro l
    have g : W ≤ W+A*rejectionDeviation pl e u :=
      le_add_of_nonneg_right (mul_nonneg k.2.2.2.1.le (deviation_nonneg pl e u))
    have z := (inv_le_inv₀ k.2.2.1 (k.2.2.1.trans_le g)).mp (l.2 (atomic_stable r hd hp pl e k))
    apply (deviation_zero hp pl e k.2.1).mp
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [z] :
      A*rejectionDeviation pl e u ≤ 0) k.2.2.2.1) (deviation_nonneg pl e u)
  intro t
  refine ⟨mixed_cap r hd hp pl e k,?_⟩
  intro C h
  have v := degree_mixed_bound r hp pl e k.1.le k.2.1.le t h
  rw [k.2.2.2.2.1] at v
  exact (inv_le_iff_one_le_mul₀ k.2.2.1).mpr v

theorem mixed_price (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (k : MixedControl J.card P u W A) :
    IsLeast {C : ℝ | AtDensity D P C} W⁻¹ := by
  refine ⟨fun _ _ e => mixed_cap r hd hp pl e k,?_⟩
  intro C h
  obtain ⟨g,f⟩ := single_star_forest r
  obtain ⟨α,β,e,b⟩ := forest_target g hp pl (show u ∈ Set.Icc (0:ℝ) 1 from ⟨k.1.le,k.2.1.le⟩)
  have z := (b C).mp (h _ _ e)
  rwa [f,control_value hd k] at z

theorem dense_star_exact (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (dense : ((J.card:ℝ)-1)*(1-P) ≤ P^2) :
    ∃ u : ℝ, MixedContact J.card P u ∧ (∀ v, MixedContact J.card P v → v = u) ∧
      let g := mixedGap J.card P u
      IsLeast {C : ℝ | AtDensity D P C} (1-g)⁻¹ ∧
      ∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
        (e : Paths.density p R = P),
        Atomic D p R (1-g+g*rejectionDeviation pl e u)⁻¹ ∧
        (IsLeast {C : ℝ | Atomic D p R C} (1-g)⁻¹ ↔ TwoDegrees p R (P*u)) := by
  obtain ⟨u,t,v⟩ := mixed_contact hd hp pl
  have k := mixed_control hd hp pl dense t
  exact ⟨u,t,v,mixed_price r hd hp pl k,fun _ _ _ _ e =>
    ⟨atomic_stable r hd hp pl e k,mixed_extremal_iff r hd hp pl e k⟩⟩
end FormalResearch.Discrete.Paths.Fan
