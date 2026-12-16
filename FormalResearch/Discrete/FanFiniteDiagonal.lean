import FormalResearch.Discrete.FanFinitePinPower

/-!
# A shared-label draw weighted by the full power of its prior
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Z H : V → Prop}

def finiteRay (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (Z : V → Prop)
    (U : Finset I) (v : V) := overlapRay U (p 1) (fun x => clusterInside R Z x v)

def finiteDiagonal (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (Z H : V → Prop)
    (U J : Finset I) (x y : I → V) :=
  ∑ v ∈ univ.filter H, finiteRay p R Z U v x * overlapProd J (finiteMatch v) y

omit [Fintype I] [DecidableEq I] in
theorem finite_diagonal_nn (x y : I → V) : 0 ≤ finiteDiagonal p R Z H U J x y :=
  sum_nonneg fun _ _ => mul_nonneg (overlap_ray_nn (fun _ => (cluster_inside ..).1) ..)
    (overlap_prod_nn (finite_match_nn _) ..)

omit [Fintype I] [DecidableEq I] in
theorem finite_diagonal_fit (x y : I → V) (hi : i ∈ U)
    (h : 0 < finiteDiagonal p R Z H U J x y) : Z (x i) ∧ repeated R U J (sides x y) := by
  unfold finiteDiagonal at h
  obtain ⟨v,_,w⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have a : 0 < finiteRay p R Z U v x :=
    lt_of_le_of_ne (overlap_ray_nn (fun _ => (cluster_inside ..).1) ..)
      (left_ne_zero_of_mul w).symm
  have b (k : I) (hk : k ∈ U) : Z (x k) ∧ R (sides (x k) v) := by
    have f := overlap_ray_active (p 1) x a k hk
    by_cases z : Z (x k)
    · exact ⟨z,by by_contra u; simp [clusterInside,brushMark,u] at f⟩
    simp [clusterInside,z] at f
  refine ⟨(b i hi).1,?_⟩
  intro l hl k hk
  have e : v = y l := by
    by_contra g
    exact right_ne_zero_of_mul w (finite_pinned_zero hl g)
  change R (sides (x k) (y l))
  exact e ▸ (b k hk).2

omit [Fintype I] [DecidableEq I] in
theorem finite_diagonal_local (x y u w : I → V) (h : ∀ k ∈ U, x k = u k)
    (g : ∀ k ∈ J, y k = w k) :
    finiteDiagonal p R Z H U J x y = finiteDiagonal p R Z H U J u w := by
  apply sum_congr rfl
  intro v _
  have a : finiteRay p R Z U v x = finiteRay p R Z U v u := by
    unfold finiteRay overlapRay overlapProd
    congr 1
    exact prod_congr rfl (by intro k hk; rw [h k hk])
  rw [a]
  exact congrArg (_ * ·) (prod_congr rfl (by intro k hk; rw [g k hk]))

end FormalResearch.Discrete.Paths.Fan
