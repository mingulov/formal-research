import FormalResearch.Discrete.FanClusterBuild

/-!
# Scaled clipping for conditionally independent repeated columns
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {H B N M ε : ℝ} {f : (I → V) → V → ℝ}

def clusterLoad (p : Fin 2 → Law V) (J : Finset I) (H : ℝ)
    (f : (I → V) → V → ℝ) (x : I → V) :=
  clip J.card (H*(p 0).av (f x)) / H

def clusterTilt (p : Fin 2 → Law V) (J : Finset I) (H : ℝ)
    (f : (I → V) → V → ℝ) (x y : I → V) :=
  clusterLoad p J H f x * overlapRay J (p 0) (f x) y

omit [Fintype I] [DecidableEq I] in
theorem cluster_load_nn (n : ∀ x y, 0 ≤ f x y) (h : 0 < H) (x : I → V) :
    0 ≤ clusterLoad p J H f x :=
  div_nonneg (clip_nn (mul_nonneg h.le (av_nn _ (n x)))) h.le

omit [Fintype I] [DecidableEq I] in
theorem cluster_load_le (h : 0 < H) (x : I → V) :
    clusterLoad p J H f x ≤ (p 0).av (f x) := by
  rw [clusterLoad,div_le_iff₀ h,mul_comm]
  exact min_le_left _ _

omit [Fintype I] [DecidableEq I] in
theorem cluster_load_zero (n : ∀ x y, 0 ≤ f x y) (h : 0 < H) (x : I → V)
    (z : ¬ 0 < (p 0).av (f x)) : clusterLoad p J H f x = 0 :=
  le_antisymm ((cluster_load_le h _).trans (le_of_not_gt z)) (cluster_load_nn n h _)

omit [Fintype I] [DecidableEq I] in
theorem cluster_tilt_nn (n : ∀ x y, 0 ≤ f x y) (h : 0 < H) (x y : I → V) :
    0 ≤ clusterTilt p J H f x y :=
  mul_nonneg (cluster_load_nn n h _) (overlap_ray_nn (n x) ..)

theorem cluster_tilt_avg (n : ∀ x y, 0 ≤ f x y) (h : 0 < H) (J : Finset I) :
    clusterAvg (fun k _ => p k) (clusterTilt p J H f) =
      (iid I (p 1)).av (clusterLoad p J H f) := by
  apply Law.av_congr
  intro x _
  change (iid I (p 0)).av (clusterTilt p J H f x) = _
  unfold clusterTilt
  rw [Law.av_scale]
  by_cases z : 0 < (p 0).av (f x)
  · rw [overlap_ray_full _ _ z,mul_one]
  rw [cluster_load_zero n h x z,zero_mul]

theorem cluster_clip_cost (n : 0 ≤ L) (h : 0 < H) (le : k+1 ≤ d) :
    clip d (H*L)/H ≤ H^k * L^(k+1) := by
  rw [div_le_iff₀ h]
  refine le_trans (clip_le (mul_nonneg h.le n) (by omega) le) ?_
  rw [mul_pow,pow_succ H]
  exact le_of_eq (by ring)

end FormalResearch.Discrete.Paths.Fan
