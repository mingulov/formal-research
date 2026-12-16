import FormalResearch.Discrete.FanClusterPin

/-!
# One pinned column pays the earlier integration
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

omit [Fintype I] [Fintype V] in
theorem cluster_product {g : V → ℝ} (n : ∀ y, 0 ≤ g y)
    (hp : 0 < P) (v : ∀ y, P^a * g y ≤ B)
    (y : I → V) (z : j ∈ S) :
    P^(a*S.card) * overlapProd S g y ≤ B^(S.card-1)*(P^a*g (y j)) := by
  unfold overlapProd
  rw [pow_mul,← prod_const,← prod_mul_distrib,← prod_erase_mul _ _ z]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (n _))
  rw [← card_erase_of_mem z,← prod_const]
  exact prod_le_prod (fun i _ => mul_nonneg (by positivity) (n _)) (fun i _ => v _)

omit [Fintype I] in
theorem cluster_tilt_one (n : ∀ x y, 0 ≤ f x y) (h : 0 < H)
    (hp : 0 < P) (v : ∀ x y, P^a * f x y ≤ B)
    (x y : I → V) (u : S ⊆ J) (z : j ∈ S) :
    P^(a*S.card) * (clusterLoad p J H f x * overlapRay S (p 0) (f x) y) ≤
      (H*B)^(S.card-1)*(P^a*f x (y j)) := by
  have r := cluster_product (n x) hp (v x) y z
  rw [mul_pow, mul_assoc (H^_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity))
  have w : S.card-1+1 = S.card := Nat.sub_add_cancel (card_pos.mpr ⟨j,z⟩)
  have l := cluster_clip_cost (av_nn (p 0) (n x)) h
    (show S.card-1+1 ≤ J.card by rw [w]; exact card_le_card u)
  rw [w] at l
  have t := mul_le_mul_of_nonneg_right l (overlap_ray_nn (n x) S (p 0) y)
  refine (mul_le_mul_of_nonneg_left t (pow_nonneg hp.le _)).trans ?_
  by_cases b : 0 < (p 0).av (f x)
  · unfold overlapRay
    exact le_of_eq (by field_simp)
  have e : (p 0).av (f x) = 0 := le_antisymm (le_of_not_gt b) (av_nn _ (n x))
  rw [e,zero_pow (card_pos.mpr ⟨j,z⟩).ne',mul_zero,zero_mul,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (overlap_prod_nn (n x) _ _))

end FormalResearch.Discrete.Paths.Fan
