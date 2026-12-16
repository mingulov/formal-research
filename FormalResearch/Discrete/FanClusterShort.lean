import FormalResearch.Discrete.FanClusterLarge

/-!
# Restricting all earlier draws to the small surviving sector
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

def clusterShort (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (Z : V → Prop) (P : ℝ) (b : ℕ) (U : Finset I) (x : I → V) (y : V) :=
  overlapFilter (p 0) (clusterRich p R Z P b) y *
    overlapRay U (p 1) (fun v => clusterInside R Z v y) x

omit [Fintype I] [DecidableEq I] in
theorem cluster_short_nn (x : I → V) (y : V) :
    0 ≤ clusterShort p R Z P b U x y :=
  mul_nonneg (overlap_filter_nn ..)
    (overlap_ray_nn (fun v => (cluster_inside R Z v y).1) ..)

omit [Fintype I] [DecidableEq I] in
theorem cluster_short_fit (x : I → V) (y : V) (g : 0 < clusterShort p R Z P b U x y)
    (i : I) (hi : i ∈ U) : Z (x i) ∧ R (sides (x i) y) := by
  have a := (strict_mul (overlap_filter_nn ..)
    (overlap_ray_nn (fun v => (cluster_inside R Z v y).1) ..)).mp g
  have f := overlap_ray_active (p 1) x a.2 i hi
  by_cases z : Z (x i)
  · exact ⟨z,by by_contra u; simp [clusterInside,brushMark,u] at f⟩
  simp [clusterInside,z] at f

theorem cluster_short_mass (hp : 0 < P) (nb : 1 ≤ b)
    (u : 0 < (p 0).mass (clusterRich p R Z P b)) (U : Finset I) :
    (iid I (p 1)).av (fun x => (p 0).av (clusterShort p R Z P b U x)) = 1 := by
  rw [Law.av_comm]
  refine Eq.trans ?_ (overlap_filter_full u)
  apply Law.av_congr
  intro y _
  unfold clusterShort
  rw [Law.av_scale]
  by_cases l : clusterRich p R Z P b y
  · have g : 0 < (p 1).av (fun v => clusterInside R Z v y) :=
      overlap_positive nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp l
    rw [overlap_ray_full _ _ g,mul_one]
  simp [overlapFilter,l]

theorem cluster_short_pin (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    (T : Scope 2 I) (z : Assignment 2 I V) (y : V) :
    P^(U ∩ T 1).card * (block (brushPinned p T z 1)).av
        (fun x => clusterShort p R Z P b U x y) ≤
      2 * overlapFilter (p 0) (clusterRich p R Z P b) y := by
  unfold clusterShort
  rw [Law.av_scale,mul_left_comm,mul_comm (2:ℝ)]
  by_cases l : clusterRich p R Z P b y
  · apply mul_le_mul_of_nonneg_left _ (overlap_filter_nn ..)
    exact overlap_ray_pay (fun v => (cluster_inside R Z v y).1)
      (fun v => (cluster_inside R Z v y).2)
      (overlap_positive nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp l)
      (fun _ h => overlap_power nb (by norm_num : (0:ℝ) < 1/8) (by norm_num)
        hp l (h.trans ab)) hp T z
  simp [overlapFilter,l]

end FormalResearch.Discrete.Paths.Fan
