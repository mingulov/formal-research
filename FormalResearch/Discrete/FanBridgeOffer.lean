import FormalResearch.Discrete.FanBridgeBill

/-!
# Four central projections suffice for every pin
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_slice (r : Brush A U i a b) (n : 0 ≤ P) (u : ∀ x y, 0 ≤ F x y)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    let q := brushPinned p T z
    let t := if a ∈ T 0 then 1 else 0
    let k := (U.erase i ∩ T 1).card
    P^Paths.price (paths A) T * (brushPrior q).av (brushWeight U i a b R F) ≤
      P^((if i ∈ T 1 then 1 else 0) + (if b ∈ T 0 then U.card else 0)) *
      (q 1 i).av (fun x => (q 0 b).av (brushBill U.card P p R F t k x)) := by
  intro q t k
  rw [brush_price r,brush_extract_two _ r.distinct,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg n _)
  rw [← Law.av_scale]
  apply Law.av_le
  intro x
  have e : brushRow R (q 0 a) x ≤ brushRow R (p 0) x ^ (1-t) := by
    by_cases h : a ∈ T 0
    · simpa [t,h] using (brush_row (R:=R) (q 0 a) x).2
    simp [t,h,q,brushPinned]
  rw [mul_comm _ (brushRow R (q 0 a) x),← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro y
  have m := brush_spokes p R T z (U.erase i) y
  rw [card_erase_of_mem r.base] at m
  have g := mul_nonneg (brush_mark_nn R x y) (u x y)
  have a₁ := mul_le_mul e (mul_le_mul_of_nonneg_left m g)
    (mul_nonneg g (prod_nonneg (fun _ _ => (brush_col _ _).1)))
    (pow_nonneg (brush_row _ _).1 _)
  refine (mul_le_mul_of_nonneg_left a₁ (pow_nonneg n (t+k))).trans_eq ?_
  unfold brushBill k t
  rw [pow_add]
  ring

structure BrushOffer (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (F : V → V → ℝ) (M : ℝ) : Prop where
  free : ∀ t k, t ≤ 1 → k ≤ s-1 →
    (p 1).av (fun x => (p 0).av (brushBill s P p R F t k x)) ≤ M
  left : ∀ t k, t ≤ 1 → k ≤ s-1 → ∀ x,
    P * (p 0).av (brushBill s P p R F t k x) ≤ M
  right : ∀ t k, t ≤ 1 → k ≤ s-1 → ∀ y,
    P^s * (p 1).av (fun x => brushBill s P p R F t k x y) ≤ M
  both : ∀ t k, t ≤ 1 → k ≤ s-1 → ∀ x y,
    P^(1+s) * brushBill s P p R F t k x y ≤ M

theorem brush_eval (x : V) (g : V → ℝ) : (brushFixed x).av g = g x := by
  simp [brushFixed,Law.av]

theorem brush_build (r : Brush A U i a b) (hp : 0 < P) (e : Paths.density p R = P)
    (n : ∀ x y, 0 ≤ F x y) (w : 0 < brushTotal U.card P p R F)
    (o : BrushOffer U.card P p R F (C * brushTotal U.card P p R F)) :
    Atomic A p R C := by
  apply brush_tilt (brush_weight_nn n) (brush_support r F)
    ((brush_total r p R F P).symm ▸ w)
  intro T z
  rw [e,brush_total r p R F P]
  refine (brush_slice (p:=p) (R:=R) r hp.le n T z).trans ?_
  let t := if a ∈ T 0 then 1 else 0
  let k := (U.erase i ∩ T 1).card
  have v : t ≤ 1 := by unfold t; split <;> omega
  have l : k ≤ U.card-1 := (card_le_card inter_subset_left).trans_eq (card_erase_of_mem r.base)
  by_cases f : i ∈ T 1 <;> by_cases g : b ∈ T 0
  · simpa only [brushPinned,f,g,if_pos,brush_eval] using o.both t k v l (z 1 i) (z 0 b)
  · simpa only [brushPinned,f,g,↓reduceIte,brush_eval,add_zero,pow_one] using o.left t k v l (z 1 i)
  · simpa only [brushPinned,f,g,↓reduceIte,brush_eval,zero_add] using o.right t k v l (z 0 b)
  simpa only [brushPinned,f,g,↓reduceIte,zero_add,pow_zero,one_mul] using o.free t k v l

end FormalResearch.Discrete.Paths.Fan
