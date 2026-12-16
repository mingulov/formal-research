import FormalResearch.Discrete.FanClusterExtract

/-!
# Attaching the large row at constant excess cost
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {x : I → V}

theorem cluster_join_full (u : clusterZone p R P W.card (x i)) (nb : 1 ≤ W.card)
    (hp : 0 < P) :
    clusterJoinAvg p R P U W i j (fun k _ => p k) x = 1 := by
  have n := (mul_pos (by norm_num : (0:ℝ) < 1/64) (pow_pos hp _)).trans_le u
  refine Eq.trans ?_ (overlap_filter_full n)
  apply Law.av_congr
  intro y _
  by_cases a : clusterAttach p R P W.card (x i) y
  · have t := overlap_positive nb (by norm_num : (0:ℝ) < 1/8)
      (by norm_num) hp a.1
    have f := overlap_ray_full (p 1) (W \ U)
      (show 0 < (p 1).av (fun v => brushMark R v y) from t)
    change _ * (iid I (p 1)).av (overlapRay _ _ _) = _
    rw [f,mul_one]
    rfl
  simp [clusterJoin,overlapFilter,a]

theorem cluster_join_pay (u : clusterZone p R P W.card (x i)) (nb : 1 ≤ W.card)
    (hp : 0 < P) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(if j ∈ T 0 then W.card else 0) * P^((W \ U) ∩ T 1).card *
      clusterJoinAvg p R P U W i j (brushPinned p T z) x ≤ 128 := by
  have h := overlap_filter_pay W.card hp (by norm_num : (0:ℝ) < 1/64)
    (by norm_num) u j T z
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by norm_num : (2:ℝ)*(1/64)⁻¹ = 128))
  unfold clusterJoinAvg
  rw [← Law.av_scale,← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro y
  by_cases a : clusterAttach p R P W.card (x i) y
  · have g := overlap_leaf_cost (S:=W \ U) (card_le_card sdiff_subset)
      nb hp (by norm_num : (0:ℝ) < 1/8) (by norm_num) a.1 T z
    have p' := mul_le_mul_of_nonneg_left g (mul_nonneg
      (pow_nonneg hp.le (if j ∈ T 0 then W.card else 0))
      (overlap_filter_nn (p 0) (clusterAttach p R P W.card (x i)) y))
    unfold clusterJoin
    linarith only [p']
  simp [clusterJoin,overlapFilter,a]

end FormalResearch.Discrete.Paths.Fan
