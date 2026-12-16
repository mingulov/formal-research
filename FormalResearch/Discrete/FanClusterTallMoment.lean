import FormalResearch.Discrete.FanClusterTall

/-!
# A fixed proportion of the entire high moment survives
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

theorem cluster_moment_floor (e : Paths.density p R = P) (a : ℕ) :
    P^a ≤ moment (p 0) (brushCol R (p 1)) a := by
  have t := moment_gap (p 0) (q:=brushCol R (p 1)) (fun _ => (brush_col _ _).1) 0 a
  rw [(brush_means p R).2,e,zero_add] at t
  simpa [moment,Law.av_const] using t

theorem cluster_moment_one (hp : 0 < P) (e : Paths.density p R = P) (a : ℕ) :
    1 ≤ clusterMoment p R P a := by
  rw [clusterMoment,le_inv_mul_iff₀ (by positivity),mul_one]
  exact cluster_moment_floor e a

theorem cluster_recover (ha : 1 ≤ a) (hp : 0 < P) (pl : P ≤ 1)
    (n : 0 < η) (l : η ≤ 1/8) (nz : 0 ≤ L) (u : 0 ≤ D) (v : D ≤ 1)
    (w : D-L ≤ P-η) :
    η/2*D^a ≤ L*D^(a-1) + η/2*(1-η/2)*P^a := by
  by_cases r : P-η/2 ≤ D
  · have g : η/2 ≤ L := by linarith only [r,w]
    have k : η/2*D^a ≤ L*D^(a-1) := by
      conv_lhs => rw [show D^a = D*D^(a-1) by
        rw [← pow_succ',Nat.sub_add_cancel ha],← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_of_le_one_right (by positivity) v).trans g
    exact k.trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by positivity) (by linarith)) (by positivity)))
  have h : 0 ≤ 1-η/2 := by linarith
  have s : D ≤ (1-η/2)*P := by nlinarith only [pl,n,r]
  have t := pow_le_pow_left₀ u s a
  rw [mul_pow] at t
  have y := pow_le_pow_of_le_one h (by linarith) ha
  rw [pow_one] at y
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg nz (pow_nonneg u _)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_right y (by positivity)))
    (by positivity)

theorem cluster_tall_mass (hi : i ∈ U) (hp : 0 < P) (e : Paths.density p R = P)
    (n : 0 < η) (l : η ≤ 1/8) (z : 1+η ≤ (p 1).mass Z+P) :
    η^2/4*clusterMoment p R P U.card ≤
      (iid I (p 1)).av (fun x => (p 0).av (clusterTall R Z P U i x)) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  have s := (p 0).av_le (fun y => cluster_recover (card_pos.mpr ⟨i,hi⟩)
    hp pl n l (cluster_degree p R Z y).1 (brush_col (R:=R) (p 1) y).1
    (brush_col (R:=R) (p 1) y).2 (by linarith only [z,(cluster_degree p R Z y).2.2.2]))
  rw [Law.av_scale,Law.av_add,Law.av_const] at s
  have m := mul_le_mul_of_nonneg_left (cluster_moment_floor e U.card)
    (show 0 ≤ η/2*(1-η/2) by nlinarith)
  unfold moment at m
  rw [Law.av_comm]
  simp_rw [cluster_tall_mean p R Z P hi]
  rw [Law.av_scale,clusterMoment,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold moment
  linarith only [s,m]

end FormalResearch.Discrete.Paths.Fan
