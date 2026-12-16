import FormalResearch.Discrete.FanClusterTallPay

/-!
# A bounded extension independent of the second width in the large zone
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {η : ℝ}

def clusterLargePrice (d : ℕ) (η : ℝ) := 128*(((η^2/8)⁻¹)^d/(η^2/8))

theorem cluster_large (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (hp : 0 < P) (e : Paths.density p R = P) (n : 0 < η) (l : η ≤ 1/8)
    (v : 1+η ≤ (p 1).mass (clusterZone p R P W.card)+P) :
    Atomic A p R (clusterLargePrice J.card η) := by
  let Z := clusterZone p R P W.card
  let ε := η^2/8
  let H := ε⁻¹
  have a : 0 < ε := by unfold ε; positivity
  have b : 1 ≤ H := (one_le_inv₀ a).mpr (by unfold ε; nlinarith)
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  have hi := (cluster_shared r).1
  have u : ClusterControl p R P U W J i (clusterTall R Z P U i)
      H 1 1 (clusterMoment p R P U.card) ε (H^J.card) := by
    refine ⟨cluster_tall_nn hp,?_,cluster_tall_fit,zero_lt_one.trans_le b,
      zero_le_one,a,(zero_lt_one.trans_le (one_le_pow₀ b)).le,
      cluster_moment_one hp e _,cluster_tall_retained hd hi hp e n l v,
      ?_,cluster_tall_fixed hp,?_,?_⟩
    · intro x z h
      funext y
      unfold clusterTall
      have g : overlapProd U (fun z => brushMark R z y) x =
          overlapProd U (fun z => brushMark R z y) z :=
        prod_congr rfl (by intro k hk; rw [h k hk])
      rw [g,h i hi]
    · intro T z
      exact (cluster_tall_unmarked hp e U i Z T z).trans
        (le_mul_of_one_le_left (zero_le_one.trans (cluster_moment_one hp e _)) (one_le_pow₀ b))
    · intro T z y
      exact mul_le_one₀ (pow_le_one₀ hp.le pl)
        (av_nn _ (fun x => mul_nonneg (by positivity) (cluster_tall_nn hp x y)))
        (Law.av_bound _ (fun x => cluster_tall_fixed hp x y))
    intro k _ t
    rw [mul_one,mul_one]
    exact pow_le_pow_right₀ b (by omega)
  exact cluster_transfer r u hp e

end FormalResearch.Discrete.Paths.Fan
