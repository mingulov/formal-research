import FormalResearch.Discrete.FanClusterOne

/-!
# One-column envelopes suffice at every pin width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
/-- A single column envelope. B pays a fixed column value pointwise,
N pays one after averaging over the remaining earlier variables. -/
structure ClusterControl (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (U W J : Finset I) (i : I) (f : (I → V) → V → ℝ)
    (H B N M ε K : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ f x y
  site : ∀ x v, (∀ k ∈ U, x k = v k) → f x = f v
  support : ∀ x y, 0 < f x y → clusterZone p R P W.card (x i) ∧ common R U x y
  nh : 0 < H
  nb : 0 ≤ B
  ne : 0 < ε
  nk : 0 ≤ K
  scale : 1 ≤ M
  mass : ε*M ≤ (iid I (p 1)).av (clusterLoad p J H f)
  unmarked : ∀ T z, P^(U ∩ T 1).card *
    (block (brushPinned p T z 1)).av (fun x => (p 0).av (f x)) ≤ K*M
  fixed : ∀ x y, P^U.card * f x y ≤ B
  marked : ∀ T z y, P^(U ∩ T 1).card *
    (block (brushPinned p T z 1)).av (fun x => P^U.card * f x y) ≤ N
  rate : ∀ l : ℕ, 1 ≤ l → l ≤ J.card → (H*B)^(l-1)*N ≤ K

variable {H B N M ε : ℝ} {f : (I → V) → V → ℝ}

theorem cluster_control_pay (u : ClusterControl p R P U W J i f H B N M ε K)
    (hp : 0 < P) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^clusterBill U J T * clusterAvg (brushPinned p T z) (clusterTilt p J H f) ≤ K*M := by
  by_cases e : J ∩ T 0 = ∅
  · rw [clusterBill,e,card_empty,Nat.mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left (cluster_tilt_free u.nn u.nh T z e)
      (pow_nonneg hp.le _)).trans (u.unmarked T z)
  obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr e
  have a := u.rate _ (card_pos.mpr ⟨s,hs⟩) (card_le_card inter_subset_left)
  have b := u.marked T z (z 0 s)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b (pow_nonneg (mul_nonneg u.nh.le u.nb)
    ((J ∩ T 0).card-1))).trans (a.trans (le_mul_of_one_le_right u.nk u.scale)))
  rw [clusterBill,pow_add,mul_comm (P^(U.card*_)),mul_assoc,
    mul_left_comm ((H*B)^_) (P^_),clusterAvg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro x
  rw [cluster_tilt_reduce u.nn u.nh]
  exact cluster_tilt_one u.nn u.nh hp u.fixed x (z 0) inter_subset_left hs

end FormalResearch.Discrete.Paths.Fan
