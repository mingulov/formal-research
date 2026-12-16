import FormalResearch.Discrete.FanClusterJoin

/-!
# From the repeated rows to all cylinder constraints simultaneously
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {F : (I → V) → (I → V) → ℝ}

theorem cluster_inactive (u : ClusterBase p R P U W J i j F C)
    (x : I → V) (n : ¬ clusterZone p R P W.card (x i)) (q : Law (I → V)) :
    q.av (F x) = 0 := by
  have e : F x = fun _ => 0 := by
    funext y
    exact le_antisymm (le_of_not_gt fun g => n (u.support x y g).1) (u.nn x y)
  rw [e,Law.av_const]

theorem cluster_build (r : ClusterRows A U W J i j) (u : ClusterBase p R P U W J i j F C)
    (hp : 0 < P) (e : Paths.density p R = P) : Atomic A p R (128*C) := by
  have nb : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  have m : (Paths.prior p).av (clusterWeight p R P U W i j F) =
      clusterAvg (fun k _ => p k) F := by
    refine (cluster_extract r u (fun k _ => p k)).trans ?_
    apply Law.av_congr
    intro x _
    by_cases h : clusterZone p R P W.card (x i)
    · rw [cluster_join_full h nb hp,mul_one]
    rw [cluster_inactive u x h,zero_mul]
  refine brush_tilt (cluster_weight_nn u) (cluster_weight_fit r u)
    (m.symm ▸ u.full) ?_
  intro T z
  rw [e,m,mul_assoc (128:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.pay T z) (by norm_num : (0:ℝ) ≤ 128))
  rw [cluster_price r,pow_add,pow_add,cluster_extract r u]
  unfold clusterAvg
  rw [← Law.av_scale,← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro x
  by_cases h : clusterZone p R P W.card (x i)
  · have f := mul_le_mul_of_nonneg_left (cluster_join_pay (U:=U) (j:=j) h nb hp T z)
      (mul_nonneg (pow_nonneg hp.le (clusterBill U J T))
        (av_nn (block (brushPinned p T z 0)) (u.nn x)))
    linarith only [f]
  rw [cluster_inactive u x h,zero_mul,mul_zero,mul_zero,mul_zero]

end FormalResearch.Discrete.Paths.Fan
