import FormalResearch.Discrete.FanClusterRate

/-!
# From the last-column estimate to every intermediate pin
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x η : ℝ} {Z : V → Prop}

theorem cluster_every_fee (hd : 2 ≤ d) (da : d ≤ a) (hp : 0 < P) (nh : 0 ≤ h) (lh : h ≤ 1)
    (nx : 1 < x) (z : P*h^(d-1)*x^d ≤ 1) (kc : 1 ≤ K)
    (nb : 0 < β) (g : P/(16*b) ≤ β) (vb : 1 ≤ b) (bnd : (b:ℝ) ≤ K*x^a)
    (ph : P^a ≤ 2*h^a) (l : ℕ) (ld : l ≤ d) :
    (h^a*(2/β))^(l-1)*(P^a*(2/β)) ≤ clusterMaxFee d x K := by
  rcases le_total (h^a*(2/β)) 1 with u|u
  · refine le_trans ?_ (le_max_left _ _)
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) u)).trans ?_
    linarith only [u,mul_le_mul_of_nonneg_right ph (show 0 ≤ 2/β by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ u (Nat.sub_le_sub_right ld 1)) (by positivity)).trans
      (cluster_last_fee hd da hp nh lh nx z kc nb g vb bnd)

theorem cluster_zone_cut (hp : 0 < P) (nb : 1 ≤ b) (ab : a ≤ b)
    (u : 0 < (p 0).mass (clusterRich p R Z P b)) :
    0 < (p 1).mass Z ∧ P^a ≤ 2*((p 1).mass Z)^a := by
  obtain ⟨y,hy⟩ : ∃ y, clusterRich p R Z P b y := by
    by_contra! g
    rw [Law.mass_empty _ g] at u
    exact (lt_irrefl _ u)
  have v : overlapCut (1/8) P b ((p 1).mass Z) :=
    le_trans (show P*(1-(1/8)/b) ≤ clusterDegree p R Z y from hy)
      (cluster_degree p R Z y).2.1
  exact ⟨overlap_positive nb (by norm_num) (by norm_num) hp v,
    overlap_power nb (by norm_num) (by norm_num) hp v ab⟩

end FormalResearch.Discrete.Paths.Fan
