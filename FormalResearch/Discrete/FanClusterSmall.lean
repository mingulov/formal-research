import FormalResearch.Discrete.FanClusterAll

/-!
# The small-zone sampler at every subcritical base
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x η : ℝ}

theorem cluster_small (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (da : J.card ≤ U.card) (hp : 0 < P) (e : Paths.density p R = P)
    (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (le : η ≤ 1/8) (z : x^J.card*((1+η)^J.card*clusterBound J.card) ≤ 1)
    (v : (p 1).mass (clusterZone p R P W.card)+P ≤ 1+η) :
    Atomic A p R (128*(clusterMaxFee J.card x K/retained J.card)) := by
  let Z := clusterZone p R P W.card
  let h := (p 1).mass Z
  let β := (p 0).mass (clusterRich p R Z P W.card)
  let C := clusterMaxFee J.card x K
  have b := r.size
  have vb : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  have g : P/(16*W.card) ≤ β := cluster_supply vb hp e (by linarith only [le,v])
  have nb : 0 < β := (show 0 < P/(16*W.card) by positivity).trans_le g
  obtain ⟨nh,ph⟩ := cluster_zone_cut (R:=R) (Z:=Z) (p:=p) hp vb b nb
  have s : P*h^(J.card-1)*x^J.card ≤ 1 := by
    rw [mul_comm]
    refine le_trans ?_ z
    exact mul_le_mul_of_nonneg_left (cluster_max hd hp.le nh.le
      (show P+h ≤ 1+η by rw [add_comm]; exact v)) (pow_nonneg (zero_le_one.trans nx.le) _)
  have c : 2 ≤ C := le_max_left _ _
  have u : ClusterControl p R P U W J i (clusterShort p R Z P W.card U)
      (h^U.card) (2/β) (P^U.card*(2/β)) 1 (retained J.card) C := by
    refine ⟨cluster_short_nn,?_,?_,pow_pos nh _,by positivity,
      (retained_spec hd).1,by linarith only [c],le_rfl,?_,?_,
      cluster_short_fixed hp vb b rfl,cluster_short_marked hp vb b rfl,?_⟩
    · intro x y t
      funext w
      unfold clusterShort overlapRay overlapProd
      congr 2
      exact prod_congr rfl (by intro k hk; rw [t k hk])
    · intro x y h
      exact ⟨(cluster_short_fit x y h i (cluster_shared r).1).1,
        fun k hk => (cluster_short_fit x y h k hk).2⟩
    · rw [mul_one]
      exact cluster_short_retained hd hp vb nb nh U
    · intro T w
      rw [mul_one]
      exact (cluster_short_unmarked hp vb b nb T w).trans c
    intro l _ ld
    exact cluster_every_fee hd da hp nh.le ((p 1).mass_one Z) nx s kc nb g vb bnd ph l ld
  exact cluster_transfer r u hp e

end FormalResearch.Discrete.Paths.Fan
