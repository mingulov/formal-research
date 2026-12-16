import FormalResearch.Discrete.FanClusterBase

/-!
# Factoring the two private parts under any product law
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {F : (I → V) → (I → V) → ℝ}

theorem cluster_extract (r : ClusterRows A U W J i j) (u : ClusterBase p R P U W J i j F C)
    (q : Fin 2 → I → Law V) :
    (brushPrior q).av (clusterWeight p R P U W i j F) =
    (block (q 1)).av (fun x => (block (q 0)).av (F x) * clusterJoinAvg p R P U W i j q x) := by
  let M (y x : I → V) := F x y * clusterJoin p R P W i x (y j)
  let N (v : V) := (block (q 1)).av (overlapLeaf p R (W \ U) v)
  have e (y : I → V) : (block (q 1)).av
      (fun x => M y x * overlapLeaf p R (W \ U) (y j) x) =
      (block (q 1)).av (fun x => F x y * (clusterJoin p R P W i x (y j)*N (y j))) := by
    rw [overlap_independent (q 1) (W \ U) (M y) (overlapLeaf p R (W \ U) (y j)) ?_ ?_]
    · unfold M N Law.av
      simp only [sum_mul,mul_assoc]
    · intro x v
      unfold M
      rw [u.site _ x y (by intro k hk; simp [splice,hk])]
      simp [clusterJoin,splice,(cluster_shared r).1]
    intro x v
    exact overlap_leaf_loc _ _ _ (by intro k hk; simp [splice,hk])
  rw [brushPrior,block_push]
  refine Eq.trans (b:=(block (q 0)).av (fun y => (block (q 1)).av (fun x =>
      F x y * (clusterJoin p R P W i x (y j)*N (y j))))) ?_ ?_
  · apply Law.av_congr
    intro y _
    rw [block_push]
    refine Eq.trans ?_ (e y)
    apply Law.av_congr
    intro x _
    exact Law.av_const _ (M y x * overlapLeaf p R (W \ U) (y j) x)
  rw [Law.av_comm]
  apply Law.av_congr
  intro x _
  let g (v : V) := clusterJoin p R P W i x v * N v
  rw [overlap_independent (q 0) {j} (F x) (fun y => g (y j))
    (fun y v => u.away _ _ _ (by intro k hk; simp [splice,hk]))
    (by intro y v; simp [splice])]
  rw [overlap_single (q 0) j g]
  rfl

end FormalResearch.Discrete.Paths.Fan
