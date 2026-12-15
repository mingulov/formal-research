import FormalResearch.Discrete.FanBridgeLeaves

/-!
# Cylinder prices and the two free centres
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_row (q : Law V) (x : V) :
    0 ≤ brushRow R q x ∧ brushRow R q x ≤ 1 :=
  ⟨Law.mass_nonneg q (fun y => R (sides x y)),Law.mass_one q _⟩

theorem brush_col (q : Law V) (y : V) :
    0 ≤ brushCol R q y ∧ brushCol R q y ≤ 1 :=
  ⟨Law.mass_nonneg q (fun x => R (sides x y)),Law.mass_one q _⟩

theorem brush_means (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    (p 1).av (brushRow R (p 0)) = Paths.density p R ∧
    (p 0).av (brushCol R (p 1)) = Paths.density p R :=
  ⟨(Law.av_comm (p 1) (p 0) (brushMark R)).trans (column_mean p R),column_mean p R⟩

theorem brush_price (r : Brush A U i a b) (T : Scope 2 I) :
    Paths.price (paths A) T =
      ((if i ∈ T 1 then 1 else 0) + (if b ∈ T 0 then U.card else 0)) +
      ((if a ∈ T 0 then 1 else 0) + (U.erase i ∩ T 1).card) := by
  have e (x : I) : paths A 1 x =
      (if x = i then 1 else 0) + (if x ∈ U.erase i then 1 else 0) := by
    rw [earlier_price]
    by_cases v : x ∈ U
    · have t : x ∈ parents A b := by simp [r.rows,r.distinct.symm,v]
      obtain ⟨u,_,f⟩ := mem_row.mp t
      rw [if_pos ⟨u,f⟩]
      by_cases g : x = i <;> simp [g,v,r.base]
    have n : x ≠ i := fun q => v (q.symm ▸ r.base)
    have z : ¬∃ u, A 1 u = x := by
      rintro ⟨u,q⟩
      have h : A 0 u ∈ children A x := q ▸ edge_child A u
      simp [brush_children r,n,v] at h
    simp [z,n,v]
  have f (j : I) : paths A 0 j =
      (if j = a then 1 else 0) + (if j = b then U.card else 0) := by
    rw [later_price,r.rows]
    by_cases h : j = a <;> by_cases v : j = b <;> simp [h,v,r.distinct,r.distinct.symm]
  rw [Paths.price,Fin.sum_univ_two]
  simp only [e,f,sum_add_distrib,sum_ite_eq']
  rw [← sum_filter,show (T 1).filter (fun x => x ∈ U.erase i) = U.erase i ∩ T 1 by
    ext; simp only [mem_filter,mem_inter,and_comm]]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  ac_rfl

def brushBill (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (F : V → V → ℝ) (t k : ℕ) (x y : V) :=
  brushMark R x y * F x y * (P^t * brushRow R (p 0) x ^ (1-t)) *
    (P^k * brushCol R (p 1) y ^ (s-1-k))

def brushTotal (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (F : V → V → ℝ) :=
  (p 1).av (fun x => (p 0).av (brushBill s P p R F 0 0 x))

theorem brush_total (r : Brush A U i a b) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (F : V → V → ℝ) (P : ℝ) :
    (Paths.prior p).av (brushWeight U i a b R F) = brushTotal U.card P p R F := by
  rw [show Paths.prior p = brushPrior (I:=I) (fun j _ => p j) by rfl,
    brush_extract_two _ r.distinct]
  apply Law.av_congr
  intro x _
  simp only [brushBill,prod_const,card_erase_of_mem r.base,pow_zero,one_mul,
    Nat.sub_zero,pow_one,Law.av,sum_mul]
  apply sum_congr rfl
  intro y _
  ring

omit [Fintype I] in
theorem brush_spokes (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (T : Scope 2 I) (z : Assignment 2 I V) (L : Finset I) (y : V) :
    ∏ j ∈ L, brushCol R (brushPinned p T z 1 j) y ≤
      brushCol R (p 1) y ^ (L.card - (L ∩ T 1).card) := by
  let Q := L ∩ T 1
  have e : Q ⊆ L := inter_subset_left
  rw [← prod_sdiff e,← card_sdiff_of_subset e]
  have v : (∏ j ∈ L \ Q, brushCol R (brushPinned p T z 1 j) y) =
      brushCol R (p 1) y ^ (L \ Q).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro j hj
    obtain ⟨m,n⟩ := mem_sdiff.mp hj
    simp [brushPinned,show j ∉ T 1 from fun k => n (mem_inter.mpr ⟨m,k⟩)]
  rw [v]
  exact mul_le_of_le_one_right (pow_nonneg (brush_col _ _).1 _)
    (prod_le_one (fun _ _ => (brush_col _ _).1) (fun _ _ => (brush_col _ _).2))

end FormalResearch.Discrete.Paths.Fan
