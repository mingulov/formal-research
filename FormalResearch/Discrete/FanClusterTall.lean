import FormalResearch.Discrete.FanClusterTransfer

/-!
# Large-zone sampling and the restricted first factor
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

/-- The large-zone branch keeps the ordinary common-neighbour law
except for one earlier restriction, at the shared site. -/
def clusterTall (R : (Fin 2 → V) → Prop) (Z : V → Prop) (P : ℝ)
    (U : Finset I) (i : I) (x : I → V) (y : V) :=
  (P^U.card)⁻¹ *
    (if Z (x i) then overlapProd U (fun z => brushMark R z y) x else 0)

def clusterMoment (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (a : ℕ) :=
  (P^a)⁻¹ * moment (p 0) (brushCol R (p 1)) a

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem cluster_tall_nn (hp : 0 < P) (x : I → V) (y : V) :
    0 ≤ clusterTall R Z P U i x y := by
  unfold clusterTall
  split
  · exact mul_nonneg (by positivity) (overlap_prod_nn (fun z => brush_mark_nn R z y) ..)
  rw [mul_zero]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem cluster_tall_fixed (hp : 0 < P) (x : I → V) (y : V) :
    P^U.card * clusterTall R Z P U i x y ≤ 1 := by
  rw [clusterTall,mul_inv_cancel_left₀ (pow_pos hp _).ne']
  split
  · exact prod_le_one (fun _ _ => brush_mark_nn ..) (fun _ _ => brush_mark_one ..)
  exact zero_le_one

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem cluster_tall_fit (x : I → V) (y : V) (h : 0 < clusterTall R Z P U i x y) :
    Z (x i) ∧ common R U x y := by
  by_cases a : Z (x i)
  · refine ⟨a,?_⟩
    intro k hk
    by_contra b
    have t : overlapProd U (fun z => brushMark R z y) x = 0 :=
      prod_eq_zero hk (by simp [brushMark,show ¬ R (sides (x k) y) from b])
    simp [clusterTall,t] at h
  simp [clusterTall,a] at h

theorem cluster_tall_mean (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (Z : V → Prop) (P : ℝ) (hi : i ∈ U) (y : V) :
    (iid I (p 1)).av (fun x => clusterTall R Z P U i x y) =
      (P^U.card)⁻¹ * (clusterDegree p R Z y * brushCol R (p 1) y^(U.card-1)) := by
  have t (x : I → V) : (if Z (x i) then overlapProd U (fun z => brushMark R z y) x else 0) =
      clusterInside R Z (x i) y * ∏ j ∈ U.erase i, brushMark R (x j) y := by
    by_cases a : Z (x i)
    · simp only [a,↓reduceIte,clusterInside,overlapProd]
      exact (mul_prod_erase _ _ hi).symm
    simp [clusterInside,a]
  unfold clusterTall
  simp_rw [t]
  rw [Law.av_scale,iid,brush_extract (fun _ : I => p 1) (U.erase i)
    (notMem_erase i U) (fun z => clusterInside R Z z y) (fun z => brushMark R z y),
    prod_const,card_erase_of_mem hi]
  rfl

end FormalResearch.Discrete.Paths.Fan
