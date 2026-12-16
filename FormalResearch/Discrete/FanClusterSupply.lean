import FormalResearch.Discrete.FanClusterSector

/-!
# Quantitative supply of columns surviving the restriction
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

def clusterRich (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (Z : V → Prop)
    (P : ℝ) (b : ℕ) (y : V) := overlapCut (1/8) P b (clusterDegree p R Z y)

/-- Unless almost a full complementary sector survives, the density
is bounded away from one. -/
theorem cluster_contrast (nb : 1 ≤ b) (hp : 0 < P) (e : Paths.density p R = P)
    (v : (p 1).mass (clusterZone p R P b) + P ≤ 1+1/8) : P ≤ 3/4 := by
  by_contra! g
  let Z := clusterZone p R P b
  let G := clusterGood p R P b
  have t : (1/8)*P^b ≤ (p 0).mass G := overlap_rich nb (by norm_num) (by norm_num) hp e
  have u : (1/4)*(p 0).mass G ≤ (p 0).av (clusterDrop p R P b) := by
    rw [Law.mass,← Law.av_scale]
    apply Law.av_le
    intro y
    by_cases a : G y
    · rw [if_pos a,clusterDrop,if_pos a]
      have h : (1:ℝ) ≤ b := by exact_mod_cast nb
      have l : 7/8*P ≤ brushCol R (p 1) y := by
        refine le_trans ?_ (show P*(1-(1/8)/b) ≤ brushCol R (p 1) y from a)
        linarith only [mul_le_mul_of_nonneg_left (div_le_self
          (by norm_num : (0:ℝ) ≤ 1/8) h) hp.le]
      linarith only [g,v,l,(cluster_degree p R (clusterZone p R P b) y).2.1]
    rw [if_neg a,mul_zero]
    exact cluster_drop_nn _ _ _ _ _
  linarith only [u,cluster_drop p R hp b,t,pow_pos hp b]

theorem cluster_decay (nb : 1 ≤ b) (hp : 0 < P) (pl : P ≤ 3/4) :
    (1/64)*P^b ≤ P/(16*b) := by
  have z := tangent hp.le zero_le_one b
  rw [one_pow] at z
  have k : (b:ℝ)*P^(b-1) ≤ 4 := by
    linarith only [z,pow_pos hp b,mul_le_mul_of_nonneg_left pl
      (show 0 ≤ (b:ℝ)*P^(b-1) by positivity)]
  rw [le_div_iff₀ (by positivity),show P^b = P^(b-1)*P by
    rw [← pow_succ,Nat.sub_add_cancel nb]]
  linarith only [mul_le_mul_of_nonneg_right k hp.le]

/-- Reusing the same column cut is enough: a below-cut restricted
column can exceed the cut originally only by the mass it lost. -/
theorem cluster_supply (nb : 1 ≤ b) (hp : 0 < P) (e : Paths.density p R = P)
    (v : (p 1).mass (clusterZone p R P b) + P ≤ 1+1/8) :
    P/(16*b) ≤ (p 0).mass (clusterRich p R (clusterZone p R P b) P b) := by
  let Z := clusterZone p R P b
  let H := clusterRich p R Z P b
  let u := P*(1-(1/8)/b)
  have t : P ≤ u + (p 0).mass H + (p 0).av (clusterDrop p R P b) := by
    conv_lhs => rw [← e,← (brush_means p R).2]
    conv_rhs => lhs; lhs; rw [← (p 0).av_const u]
    rw [Law.mass,← Law.av_add,← Law.av_add]
    apply Law.av_le
    intro y
    have z := cluster_drop_nn p R P b y
    by_cases a : H y
    · rw [if_pos a]
      have n : 0 < u := mul_pos hp (overlap_base nb (by norm_num) (by norm_num))
      linarith only [n,z,(brush_col (R:=R) (p 1) y).2]
    rw [if_neg a,add_zero]
    by_cases l : clusterGood p R P b y
    · rw [clusterDrop,if_pos l]
      linarith only [show clusterDegree p R (clusterZone p R P b) y < u from lt_of_not_ge a]
    exact (show brushCol R (p 1) y < u from lt_of_not_ge l).le.trans
      (le_add_of_nonneg_right z)
  have j := (cluster_drop p R hp b).trans (cluster_decay nb hp (cluster_contrast nb hp e v))
  have k : u = P-2*(P/(16*b)) := by unfold u; field_simp; ring
  change _ ≤ (p 0).mass H
  linarith only [k,j,t]

end FormalResearch.Discrete.Paths.Fan
