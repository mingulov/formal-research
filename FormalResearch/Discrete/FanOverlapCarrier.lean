import FormalResearch.Discrete.FanOverlapShape

/-!
# A reusable sampler on the shared sites and the two row labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapGood (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (θ P : ℝ) (n : ℕ)
    (S : Finset I) (x : I → V) (y : V) :=
  overlapCut θ P n (brushCol R (p 1) y) ∧ ∀ k ∈ S, R (sides (x k) y)

def overlapAvg (q : Fin 2 → I → Law V) (i j : I) (F : (I → V) → V → V → ℝ) :=
  (q 0 i).av (fun y => (q 0 j).av (fun z => (block (q 1)).av (fun x => F x y z)))

structure OverlapCarrier (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (θ P : ℝ)
    (i j : I) (U W : Finset I) (F : (I → V) → V → V → ℝ) (C : ℝ) : Prop where
  nn : ∀ x y z, 0 ≤ F x y z
  site : ∀ x v y z, (∀ k ∈ U ∩ W, x k = v k) → F x y z = F v y z
  support : ∀ x y z, 0 < F x y z →
    overlapGood p R θ P U.card (U ∩ W) x y ∧ overlapGood p R θ P W.card (U ∩ W) x z
  full : overlapAvg (fun k _ => p k) i j F = 1
  pay : ∀ T z, P^overlapBill i j U W T * overlapAvg (brushPinned p T z) i j F ≤ C

variable {F : (I → V) → V → V → ℝ}

def overlapLeaf (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (S : Finset I) (y : V) := overlapRay S (p 1) (fun v => brushMark R v y)

def overlapWeight (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U W : Finset I)
    (F : (I → V) → V → V → ℝ) (x : I → V) (y z : V) :=
  F x y z * overlapLeaf p R (U \ W) y x * overlapLeaf p R (W \ U) z x

omit [Fintype I] [DecidableEq I] in
theorem overlap_leaf_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (S : Finset I) (y : V) (x : I → V) : 0 ≤ overlapLeaf p R S y x :=
  overlap_ray_nn (fun v => brush_mark_nn R v y) S _ _

omit [Fintype I] [DecidableEq I] in
theorem overlap_leaf_fit {y : V} {x : I → V} (g : 0 < overlapLeaf p R S y x) :
    ∀ k ∈ S, R (sides (x k) y) := by
  intro k hk
  have h := overlap_ray_active (p 1) x (f:=fun v => brushMark R v y) g k hk
  by_contra n
  simp [brushMark,n] at h

theorem overlap_nn (u : OverlapCarrier p R θ P i j U W F C)
    (x : I → V) (y z : V) : 0 ≤ overlapWeight p R U W F x y z :=
  mul_nonneg (mul_nonneg (u.nn x y z) (overlap_leaf_nn ..)) (overlap_leaf_nn ..)

theorem overlap_weight_support (r : OverlapRows A i j U W)
    (u : OverlapCarrier p R θ P i j U W F C) {z : Assignment 2 I V}
    (g : 0 < overlapWeight p R U W F (z 1) (z 0 i) (z 0 j)) : fits A R z := by
  have a := (strict_mul (mul_nonneg (u.nn ..) (overlap_leaf_nn ..))
    (overlap_leaf_nn ..)).mp g
  have b := (strict_mul (u.nn ..) (overlap_leaf_nn ..)).mp a.1
  obtain ⟨l,h⟩ := u.support _ _ _ b.1
  refine overlap_works (R:=R) (z:=z) r ?_ ?_
  · intro k hk
    by_cases t : k ∈ W
    · exact l.2 k (mem_inter.mpr ⟨hk,t⟩)
    exact overlap_leaf_fit b.2 k (mem_sdiff.mpr ⟨hk,t⟩)
  intro k hk
  by_cases t : k ∈ U
  · exact h.2 k (mem_inter.mpr ⟨t,hk⟩)
  exact overlap_leaf_fit a.2 k (mem_sdiff.mpr ⟨hk,t⟩)

end FormalResearch.Discrete.Paths.Fan
