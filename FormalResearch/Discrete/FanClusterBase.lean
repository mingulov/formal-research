import FormalResearch.Discrete.FanClusterShape

/-!
# What a sampler of the repeated rows needs for extension
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
def clusterAvg (q : Fin 2 → I → Law V) (F : (I → V) → (I → V) → ℝ) :=
  (block (q 1)).av (fun x => (block (q 0)).av (F x))

structure ClusterBase (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (U W J : Finset I) (i j : I) (F : (I → V) → (I → V) → ℝ)
    (C : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ F x y
  site : ∀ x v y, (∀ k ∈ U, x k = v k) → F x y = F v y
  away : ∀ x y v, (∀ k, k ≠ j → y k = v k) → F x y = F x v
  support : ∀ x y, 0 < F x y →
    clusterZone p R P W.card (x i) ∧ repeated R U J (sides x y)
  full : 0 < clusterAvg (fun k _ => p k) F
  pay : ∀ T z, P^clusterBill U J T * clusterAvg (brushPinned p T z) F ≤
    C * clusterAvg (fun k _ => p k) F

variable {F : (I → V) → (I → V) → ℝ}

def clusterJoin (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (W : Finset I) (i : I) (x : I → V) (y : V) :=
  overlapFilter (p 0) (clusterAttach p R P W.card (x i)) y

def clusterWeight (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (U W : Finset I) (i j : I) (F : (I → V) → (I → V) → ℝ)
    (z : Assignment 2 I V) :=
  F (z 1) (z 0) * clusterJoin p R P W i (z 1) (z 0 j) *
    overlapLeaf p R (W \ U) (z 0 j) (z 1)

theorem cluster_weight_nn (u : ClusterBase p R P U W J i j F C)
    (z : Assignment 2 I V) : 0 ≤ clusterWeight p R P U W i j F z :=
  mul_nonneg (mul_nonneg (u.nn ..) (overlap_filter_nn ..)) (overlap_leaf_nn ..)

theorem cluster_weight_fit (r : ClusterRows A U W J i j) (u : ClusterBase p R P U W J i j F C)
    (z : Assignment 2 I V) (g : 0 < clusterWeight p R P U W i j F z) : fits A R z := by
  have t := (strict_mul (mul_nonneg (u.nn ..) (overlap_filter_nn ..)) (overlap_leaf_nn ..)).mp g
  have v := (strict_mul (u.nn ..) (overlap_filter_nn ..)).mp t.1
  exact cluster_works r (u.support _ _ v.1).2 (overlap_filter_active v.2).2 (overlap_leaf_fit t.2)

def clusterJoinAvg (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ)
    (U W : Finset I) (i j : I) (q : Fin 2 → I → Law V) (x : I → V) :=
  (q 0 j).av (fun y => clusterJoin p R P W i x y *
    (block (q 1)).av (overlapLeaf p R (W \ U) y))

end FormalResearch.Discrete.Paths.Fan
