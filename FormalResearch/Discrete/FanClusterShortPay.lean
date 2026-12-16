import FormalResearch.Discrete.FanClusterShortKeep

/-!
# The small-zone deletion and single-column prices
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

theorem cluster_short_unmarked (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    (u : 0 < (p 0).mass (clusterRich p R Z P b)) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(U ∩ T 1).card * (block (brushPinned p T z 1)).av
      (fun x => (p 0).av (clusterShort p R Z P b U x)) ≤ 2 := by
  rw [Law.av_comm,← Law.av_scale]
  refine ((p 0).av_le (cluster_short_pin (R:=R) (Z:=Z) hp nb ab T z)).trans_eq ?_
  rw [Law.av_scale,overlap_filter_full u,mul_one]

theorem cluster_short_marked (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    (eq : (p 0).mass (clusterRich p R Z P b) = β)
    (T : Scope 2 I) (z : Assignment 2 I V) (y : V) :
    P^(U ∩ T 1).card * (block (brushPinned p T z 1)).av
      (fun x => P^U.card*clusterShort p R Z P b U x y) ≤ P^U.card*(2/β) := by
  rw [Law.av_scale,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (cluster_short_pin (R:=R) (Z:=Z) hp nb ab T z y).trans ?_
  unfold overlapFilter
  rw [← eq,div_eq_mul_inv]
  split
  · exact le_rfl
  rw [mul_zero]
  exact mul_nonneg (by norm_num) (inv_nonneg.mpr (Law.mass_nonneg ..))

omit [Fintype I] [DecidableEq I] in
theorem cluster_short_fixed (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    (eq : (p 0).mass (clusterRich p R Z P b) = β) (x : I → V) (y : V) :
    P^U.card*clusterShort p R Z P b U x y ≤ 2/β := by
  rw [clusterShort,mul_left_comm,overlapFilter,← eq,div_eq_inv_mul]
  by_cases a : clusterRich p R Z P b y
  · rw [if_pos a]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Law.mass_nonneg ..))
    have g : 0 < (p 1).av (fun v => clusterInside R Z v y) :=
      overlap_positive nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp a
    rw [overlapRay,← mul_div_assoc,div_le_iff₀ (pow_pos g _)]
    refine (mul_le_of_le_one_right (pow_nonneg hp.le _) ?_).trans
      (overlap_power nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp a ab)
    exact prod_le_one (fun _ _ => (cluster_inside ..).1) (fun _ _ => (cluster_inside ..).2)
  rw [if_neg a,zero_mul]
  exact mul_nonneg (inv_nonneg.mpr (Law.mass_nonneg ..)) (by norm_num)

end FormalResearch.Discrete.Paths.Fan
