import FormalResearch.Discrete.FanFinitePay

/-!
# Two competing small-zone estimates: identical labels or diffuse columns
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x η : ℝ}

theorem finite_compact (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (ht : 1 ≤ t)
    (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (l : Fintype.card V ≤ 3*finiteSize t U.card)
    (s : (P*x)^J.card*t^(J.card-1) ≤ 1)
    (v : (p 1).mass (clusterZone p R P W.card)+P ≤ 1+1/8) :
    Atomic A p R (128*(2*finiteBill J.card t x K)) := by
  let H := clusterRich p R (clusterZone p R P W.card) P W.card
  have nb : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  have g : P/(16*W.card) ≤ (p 0).mass H := cluster_supply nb hp e v
  have m : 0 < (p 0).mass H := (show 0 < P/(16*W.card) by positivity).trans_le g
  have size : (Fintype.card V:ℝ) ≤ 3*t^U.card := by
    have a : (Fintype.card V:ℝ) ≤ 3*finiteSize t U.card := by exact_mod_cast l
    exact a.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have z := finite_budget_power (p 0) H (card_pos.mpr r.nonempty) hp ht nx kc
    (card_pos.mpr ⟨i,(cluster_shared r).1⟩) nb g bnd size s
  exact finite_extend r hp e (fun _ h => h) (le_max_left _ _) z m

/-- Local version of the small-zone bound: the actual value of the sector
mass matters, not its maximum over all densities. -/
theorem finite_sparse (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (da : J.card ≤ U.card) (hp : 0 < P) (e : Paths.density p R = P)
    (nx : 1 < x) (kc : 1 ≤ K) (bnd : (W.card:ℝ) ≤ K*x^U.card)
    (le : η ≤ 1/8) (s : P*((p 1).mass (clusterZone p R P W.card))^(J.card-1)*x^J.card ≤ 1)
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
