import FormalResearch.Discrete.FanClusterShort

/-!
# Clipping at the exact mass of the restricted support
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Z : V → Prop}

theorem cluster_zone_mass (p : Fin 2 → Law V) (U : Finset I) (Z : V → Prop) :
    (iid I (p 1)).mass (fun x => ∀ i ∈ U, Z (x i)) = (p 1).mass Z ^ U.card :=
  (first_marginal p (fun x => ∀ i ∈ U, Z (x i))).symm.trans (overlap_all_mass p U Z)

theorem cluster_short_retained (hd : 2 ≤ J.card) (hp : 0 < P) (nb : 1 ≤ b)
    (u : 0 < (p 0).mass (clusterRich p R Z P b)) (hz : 0 < (p 1).mass Z) (U : Finset I) :
    retained J.card ≤ (iid I (p 1)).av
      (clusterLoad p J ((p 1).mass Z^U.card) (clusterShort p R Z P b U)) := by
  let H := (p 1).mass Z^U.card
  let q := iid I (p 1)
  let f := clusterShort p R Z P b U
  have n : 0 < H := pow_pos hz _
  have w : q.av (fun x => (p 0).av (f x)) = 1 := cluster_short_mass hp nb u U
  have t : retained J.card * H ≤ q.av
      (fun x => H*(p 0).av (f x) - (1-retained J.card)*(@ite ℝ (∀ i ∈ U, Z (x i)) (Classical.propDecidable _) 1 0)) := by
    rw [Law.av_sub,Law.av_scale,w,Law.av_scale]
    have a := cluster_zone_mass p U Z
    change q.av (fun x => @ite ℝ (∀ i ∈ U, Z (x i)) (Classical.propDecidable _) 1 0) = H at a
    rw [a]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ n
  rw [mul_comm H (retained J.card),← Law.av_scale]
  refine t.trans ?_
  apply Law.av_le
  intro x
  change _ ≤ H * (clip J.card (H * (p 0).av (f x))/H)
  rw [mul_div_cancel₀ _ n.ne']
  have r := av_nn (p 0) (show ∀ y, 0 ≤ f x y from cluster_short_nn x)
  by_cases a : ∀ i ∈ U, Z (x i)
  · rw [if_pos a]
    linarith only [clip_floor hd (mul_nonneg n.le r)]
  rw [if_neg a,mul_zero,sub_zero]
  have e : f x = fun _ => 0 := by
    funext y
    exact le_antisymm (le_of_not_gt (fun g => a fun i hi =>
      (cluster_short_fit x y (show 0 < clusterShort p R Z P b U x y from g) i hi).1))
      (cluster_short_nn ..)
  rw [e,Law.av_const,mul_zero]
  exact clip_nn le_rfl

end FormalResearch.Discrete.Paths.Fan
