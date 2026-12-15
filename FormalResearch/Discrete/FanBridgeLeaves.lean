import FormalResearch.Discrete.FanBridgePins

/-!
# Integrating the leaves of a singleton and a large row
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}

def brushMark (R : (Fin 2 → V) → Prop) (x y : V) : ℝ :=
  if R (sides x y) then 1 else 0

omit [Fintype V] in
theorem brush_mark_nn (R : (Fin 2 → V) → Prop) (x y : V) : 0 ≤ brushMark R x y := by
  unfold brushMark
  split <;> norm_num

def brushWeight (U : Finset I) (i a b : I) (R : (Fin 2 → V) → Prop)
    (F : V → V → ℝ) (z : Assignment 2 I V) :=
  (brushMark R (z 1 i) (z 0 b) * F (z 1 i) (z 0 b) * brushMark R (z 1 i) (z 0 a)) *
    ∏ j ∈ U.erase i, brushMark R (z 1 j) (z 0 b)

omit [Fintype I] [Fintype V] in
theorem brush_weight_nn {F : V → V → ℝ} (n : ∀ x y, 0 ≤ F x y)
    (z : Assignment 2 I V) : 0 ≤ brushWeight U i a b R F z :=
  mul_nonneg (mul_nonneg (mul_nonneg (brush_mark_nn _ _ _) (n _ _)) (brush_mark_nn _ _ _))
    (prod_nonneg fun _ _ => brush_mark_nn _ _ _)

omit [Fintype V] in
theorem brush_support (r : Brush A U i a b) (F : V → V → ℝ) (z : Assignment 2 I V)
    (h : 0 < brushWeight U i a b R F z) : fits A R z := by
  intro e
  have v : A 1 e ∈ parents A (A 0 e) := mem_row.mpr ⟨e,rfl,rfl⟩
  have eq : (fun j => z j (A j e)) = sides (z 1 (A 1 e)) (z 0 (A 0 e)) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  rw [r.rows] at v
  by_cases l : A 0 e = a
  · rw [if_pos l,mem_singleton] at v
    rw [l,v]
    by_contra n
    simp [brushWeight,brushMark,n] at h
  rw [if_neg l] at v
  by_cases t : A 0 e = b
  · rw [if_pos t] at v
    rw [t]
    by_contra n
    by_cases u : A 1 e = i
    · rw [u] at n
      simp [brushWeight,brushMark,n] at h
    have bad : (∏ j ∈ U.erase i, brushMark R (z 1 j) (z 0 b)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨u,v⟩) (by simp [brushMark,n])
    simp [brushWeight,bad] at h
  rw [if_neg t] at v
  exact (notMem_empty _ v).elim

theorem brush_extract (q : I → Law V) (T : Finset I) (h : i ∉ T) (f g : V → ℝ) :
    (block q).av (fun z => f (z i) * ∏ j ∈ T, g (z j)) =
      (q i).av f * ∏ j ∈ T, (q j).av g := by
  let t (j : I) := if j = i then f else if j ∈ T then g else fun _ => (1 : ℝ)
  have m (z : I → V) : ∏ j, t j (z j) = f (z i) * ∏ j ∈ T, g (z j) := by
    rw [← prod_subset (subset_univ (insert i T)) (by
      intro j _ n
      rw [mem_insert,not_or] at n
      simp [t,n.1,n.2]),prod_insert h]
    congr 1
    · simp [t]
    apply prod_congr rfl
    intro j hj
    have n : j ≠ i := fun e => h (e ▸ hj)
    simp [t,n,hj]
  simp_rw [← m,block_av]
  rw [← prod_subset (subset_univ (insert i T)) (by
    intro j _ n
    rw [mem_insert,not_or] at n
    simp [t,n.1,n.2,Law.av_const]),prod_insert h]
  congr 1
  · simp [t]
  apply prod_congr rfl
  intro j hj
  have n : j ≠ i := fun e => h (e ▸ hj)
  simp [t,n,hj]

def brushRow (R : (Fin 2 → V) → Prop) (q : Law V) (x : V) := q.av (brushMark R x)
def brushCol (R : (Fin 2 → V) → Prop) (q : Law V) (y : V) := q.av (fun x => brushMark R x y)

theorem brush_extract_two (q : Fin 2 → I → Law V) (h : a ≠ b)
    (F : V → V → ℝ) (U : Finset I) (i : I) (R : (Fin 2 → V) → Prop) :
    (brushPrior q).av (brushWeight U i a b R F) =
      (q 1 i).av (fun x => (q 0 b).av (fun y =>
        brushMark R x y * F x y * (∏ j ∈ U.erase i, brushCol R (q 1 j) y)) *
        brushRow R (q 0 a) x) := by
  rw [brushPrior,block_push]
  let f (y : I → V) (x : V) :=
    brushMark R x (y b) * F x (y b) * brushMark R x (y a)
  let d (y : V) := ∏ j ∈ U.erase i, brushCol R (q 1 j) y
  have m (y) :
      (block (earlier (fun j => block (q j)))).av
        (fun t => brushWeight U i a b R F (push y t)) =
      (q 1 i).av (fun x => f y x * d (y b)) := by
    rw [block_push]
    change (block (q 1)).av (fun x => (block _).av
      (fun _ => f y (x i) * ∏ j ∈ U.erase i, brushMark R (x j) (y b))) = _
    simp only [Law.av_const]
    rw [brush_extract (q 1) (U.erase i) (notMem_erase _ _) (f y)
      (fun t => brushMark R t (y b))]
    simp only [d,brushCol,Law.av,sum_mul,mul_assoc]
  simp_rw [m]
  rw [Law.av_comm]
  apply Law.av_congr
  intro x _
  have z := brush_extract (q 0) {a} (show b ∉ ({a} : Finset I) by simp [h.symm])
    (fun y => brushMark R x y * F x y * d y) (brushMark R x)
  rw [prod_singleton] at z
  refine Eq.trans ?_ z
  apply Law.av_congr
  intro y _
  rw [prod_singleton]
  unfold f
  ring

end FormalResearch.Discrete.Paths.Fan
