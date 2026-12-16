import FormalResearch.Discrete.FanOverlapCarrier

/-!
# Removing the private leaf factors at the common normalizer
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

variable {F : (I → V) → V → V → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem overlap_leaf_loc (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (y : V)
    {x v : I → V} (eq : ∀ k ∈ S, x k = v k) :
    overlapLeaf p R S y x = overlapLeaf p R S y v := by
  unfold overlapLeaf overlapRay overlapProd
  exact congrArg (fun t => t / _) (prod_congr rfl fun k hk => by rw [eq k hk])

theorem overlap_extract (u : OverlapCarrier p R θ P i j U W F C)
    (q : I → Law V) (y z : V) :
    (block q).av (fun x => overlapWeight p R U W F x y z) =
    (block q).av (fun x => F x y z) *
      (block q).av (overlapLeaf p R (U \ W) y) *
      (block q).av (overlapLeaf p R (W \ U) z) := by
  unfold overlapWeight
  rw [overlap_independent q (W \ U) (fun x => F x y z * overlapLeaf p R (U \ W) y x)
      (overlapLeaf p R (W \ U) z) ?_ ?_,
    overlap_independent q (U \ W) (fun x => F x y z) (overlapLeaf p R (U \ W) y) ?_ ?_]
  · intro x v
    exact u.site _ _ _ _ (by intro k hk; simp [splice,(mem_inter.mp hk).2])
  · intro x v
    exact overlap_leaf_loc _ _ _ (by intro k hk; simp [splice,hk])
  · intro x v
    rw [u.site (splice (W \ U) x v) x y z (by
      intro k hk; simp [splice,(mem_inter.mp hk).1])]
    exact congrArg (fun r => F x y z * r) (overlap_leaf_loc _ _ _ (by
      intro k hk; simp [splice,(mem_sdiff.mp hk).1]))
  intro x v
  exact overlap_leaf_loc _ _ _ (by intro k hk; simp [splice,hk])

theorem overlap_active_pair (u : OverlapCarrier p R θ P i j U W F C)
    (q : I → Law V) (y z : V) :
    (block q).av (fun x => F x y z) = 0 ∨
      overlapCut θ P U.card (brushCol R (p 1) y) ∧
      overlapCut θ P W.card (brushCol R (p 1) z) := by
  by_cases g : ∃ x, 0 < F x y z
  · obtain ⟨x,h⟩ := g
    exact Or.inr ⟨(u.support x y z h).1.1,(u.support x y z h).2.1⟩
  left
  have h : (fun x => F x y z) = fun _ => 0 := by
    funext x
    exact le_antisymm (le_of_not_gt (fun n => g ⟨x,n⟩)) (u.nn x y z)
  rw [h,Law.av_const]

theorem overlap_weight_full (r : OverlapRows A i j U W) (hp : 0 < P)
    (v : 0 < θ) (l : θ ≤ 1/2) (u : OverlapCarrier p R θ P i j U W F C) :
    overlapAvg (fun k _ => p k) i j (overlapWeight p R U W F) = 1 := by
  refine Eq.trans ?_ u.full
  apply Law.av_congr
  intro y _
  apply Law.av_congr
  intro z _
  rw [overlap_extract u]
  rcases overlap_active_pair u (fun _ => p 1) y z with h|⟨h,k⟩
  · rw [h,zero_mul,zero_mul]
  have n : 1 ≤ U.card := r.shared.trans (card_le_card inter_subset_left)
  have t := overlap_positive n v l hp h
  have w := overlap_positive (n.trans r.size) v l hp k
  change _ * (iid I (p 1)).av (overlapRay _ _ _) *
    (iid I (p 1)).av (overlapRay _ _ _) = _
  rw [overlap_ray_full _ _ (show 0 < (p 1).av (fun x => brushMark R x y) from t),
    overlap_ray_full _ _ (show 0 < (p 1).av (fun x => brushMark R x z) from w),
    mul_one,mul_one]

end FormalResearch.Discrete.Paths.Fan
