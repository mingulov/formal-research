import FormalResearch.Discrete.FanClusterControl

/-!
# The clipped sampler transfers one-column estimates to every event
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

theorem cluster_control_base (r : ClusterRows A U W J i j)
    (u : ClusterControl p R P U W J i f H B N M ε K) (hp : 0 < P) :
    ClusterBase p R P U W J i j (clusterTilt p J H f) (K/ε) := by
  have m := u.mass
  rw [← cluster_tilt_avg u.nn u.nh] at m
  refine ⟨cluster_tilt_nn u.nn u.nh,?_,?_,?_,(mul_pos u.ne
    (zero_lt_one.trans_le u.scale)).trans_le m,?_⟩
  · intro x v y g
    simp only [clusterTilt,clusterLoad,u.site x v g]
  · intro x y v g
    unfold clusterTilt overlapRay overlapProd
    have e : (∏ k ∈ J, f x (y k)) = ∏ k ∈ J, f x (v k) := by
      apply prod_congr rfl
      intro k hk
      rw [g k (fun z => r.separate (z ▸ hk))]
    rw [e]
  · intro x y h
    have q := (strict_mul (cluster_load_nn u.nn u.nh x) (overlap_ray_nn (u.nn x) ..)).mp h
    have e (k : I) (hk : k ∈ J) := u.support x (y k)
      (lt_of_le_of_ne (u.nn x (y k)) (overlap_ray_active (p 0) y q.2 k hk).symm)
    obtain ⟨k,hk⟩ := r.nonempty
    exact ⟨(e k hk).1,fun l hl => (e l hl).2⟩
  intro T z
  refine (cluster_control_pay u hp T z).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ u.ne]
  linarith only [mul_le_mul_of_nonneg_left m u.nk]

theorem cluster_transfer (r : ClusterRows A U W J i j)
    (u : ClusterControl p R P U W J i f H B N M ε K)
    (hp : 0 < P) (e : Paths.density p R = P) :
    Atomic A p R (128*(K/ε)) :=
  cluster_build r (cluster_control_base r u hp) hp e

end FormalResearch.Discrete.Paths.Fan
