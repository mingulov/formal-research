import FormalResearch.Discrete.FanFiniteDiagonal

/-!
# Averaging the simultaneous diagonal sampler
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Z H : V → Prop}

theorem finite_diagonal_avg (q : Fin 2 → I → Law V) :
    clusterAvg q (finiteDiagonal p R Z H U J) = ∑ v ∈ univ.filter H,
      (block (q 1)).av (finiteRay p R Z U v) * (block (q 0)).av (overlapProd J (finiteMatch v)) := by
  unfold clusterAvg finiteDiagonal
  simp only [av_sum,Law.av_scale]
  apply sum_congr rfl
  intro v _
  simp only [Law.av,sum_mul,mul_assoc]

theorem finite_diagonal_full (hp : 0 < P) (nb : 1 ≤ b)
    (g : ∀ v, H v → clusterRich p R Z P b v) (U J : Finset I) :
    clusterAvg (fun k _ => p k) (finiteDiagonal p R Z H U J) = finitePower (p 0) H J.card := by
  rw [finite_diagonal_avg,finitePower]
  apply sum_congr rfl
  intro v hv
  have a : 0 < (p 1).av (fun x => clusterInside R Z x v) :=
    overlap_positive nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp (g v (mem_filter.mp hv).2)
  change (iid I (p 1)).av (overlapRay _ _ _) * (iid I (p 0)).av (overlapProd _ _) = _
  rw [overlap_ray_full _ _ a,finite_same,one_mul]

theorem finite_ray_pin (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    {v : V} (g : clusterRich p R Z P b v)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(U ∩ T 1).card * (block (brushPinned p T z 1)).av (finiteRay p R Z U v) ≤ 2 :=
  overlap_ray_pay (fun _ => (cluster_inside ..).1) (fun _ => (cluster_inside ..).2)
    (overlap_positive nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp g)
    (fun _ h => overlap_power nb (by norm_num : (0:ℝ) < 1/8) (by norm_num) hp g (h.trans ab)) hp T z

end FormalResearch.Discrete.Paths.Fan
