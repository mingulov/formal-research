import FormalResearch.Discrete.FanClusterTallMoment

/-!
# Earlier deletion and clipped mass in the large-zone branch
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Z : V → Prop} {η ε : ℝ}

theorem cluster_tall_unmarked (hp : 0 < P) (e : Paths.density p R = P)
    (U : Finset I) (i : I) (Z : V → Prop) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(U ∩ T 1).card * (block (brushPinned p T z 1)).av
      (fun x => (p 0).av (clusterTall R Z P U i x)) ≤ clusterMoment p R P U.card := by
  let k := (U ∩ T 1).card
  have t := moment_gap (p 0) (q:=brushCol R (p 1)) (fun _ => (brush_col _ _).1) (U.card-k) k
  rw [(brush_means p R).2,e,Nat.sub_add_cancel
    (show k ≤ U.card from card_le_card inter_subset_left)] at t
  unfold clusterMoment
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity))
  rw [mul_left_comm (P^U.card)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Law.av_comm,moment,← Law.av_scale]
  apply Law.av_le
  intro y
  unfold clusterTall
  rw [Law.av_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (overlap_prod_bound p U (fun x => brush_mark_nn R x y)
    (fun x => brush_mark_one R x y) T z)
  apply Law.av_le
  intro x
  split
  · exact le_rfl
  exact overlap_prod_nn (fun x => brush_mark_nn R x y) ..

omit [Fintype I] [DecidableEq I] in
theorem cluster_load_floor {f : (I → V) → V → ℝ} (n : ∀ x y, 0 ≤ f x y)
    (hd : 2 ≤ J.card) (v : 0 < ε) (x : I → V) :
    (p 0).av (f x) - ε ≤ clusterLoad p J ε⁻¹ f x := by
  have l := clip_floor hd (mul_nonneg (inv_nonneg.mpr v.le) (av_nn (p 0) (n x)))
  rw [clusterLoad,le_div_iff₀ (inv_pos.mpr v)]
  refine le_trans ?_ l
  rw [sub_mul,mul_inv_cancel₀ v.ne']
  linarith only [(retained_spec hd).1]

theorem cluster_tall_retained (hd : 2 ≤ J.card) (hi : i ∈ U) (hp : 0 < P)
    (e : Paths.density p R = P) (n : 0 < η) (l : η ≤ 1/8) (z : 1+η ≤ (p 1).mass Z+P) :
    η^2/8*clusterMoment p R P U.card ≤
      (iid I (p 1)).av (clusterLoad p J (η^2/8)⁻¹ (clusterTall R Z P U i)) := by
  have m := cluster_tall_mass hi hp e n l z
  have w := mul_le_mul_of_nonneg_left (cluster_moment_one hp e U.card)
    (show 0 ≤ η^2/8 by positivity)
  refine le_trans ?_ ((iid I (p 1)).av_le (cluster_load_floor
    (p:=p) (f:=clusterTall R Z P U i) (cluster_tall_nn hp) hd (by positivity)))
  rw [Law.av_sub,Law.av_const]
  linarith only [m,w]

end FormalResearch.Discrete.Paths.Fan
