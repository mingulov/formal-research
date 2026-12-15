import FormalResearch.Discrete.FanJumpBound

/-!
# Distinct singleton offers can be added

Every nonempty leaf pin selects at most one diagonal offer,
regardless of the number of earlier letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {w : V → ℝ} {β : Law V}

def diagonalBill (w : V → ℝ) (v : V) (x : I → V) :=
  if x = fun _ => v then w v else 0

theorem diagonal_pin (w : V → ℝ) (S : Finset I) (x : I → V) (v : V) :
    rawPin (diagonalBill w v) S x =
      if onSet S x (fun _ => v) then w v else 0 := by
  simp only [diagonalBill,rawPin,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  split <;> simp

theorem diagonal_bill (S : Finset I) (x : I → V) (v : V) (n : ℕ) {a : ℝ} (z : 0 ≤ a)
    (b : P^n*w v ≤ a*β.p v^S.card) :
    P^n*rawPin (diagonalBill w v) S x ≤ a*leafPrior β S x := by
  rw [diagonal_pin]
  split
  next h =>
    have e : leafPrior β S x = β.p v^S.card := by
      rw [leafPrior,← prod_const]
      exact prod_congr rfl fun i hi => by rw [← h i hi]
    rwa [e]
  rw [mul_zero]
  exact mul_nonneg z (leaf_nonneg _ _ _)

theorem diagonal_prepaid (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (J : Finset I) (g : ∀ v, hit R v v) (z : ∀ v, 0 ≤ w v) (t : ∑ v, w v ≤ 1)
    (l : ∀ v n, n ≤ J.card → P^n * w v ≤ (p 0).p v ^ n)
    (m : ∀ v n, n ≤ J.card → P^(n+1) * w v ≤ (p 1).p v * (p 0).p v ^ n) :
    Prepaid (p 0) (fun v y => hit R y v) J P (∑ v, w v) (p 1).p := by
  refine ⟨diagonalBill w,?_,?_,?_,?_⟩
  · intro v x
    unfold diagonalBill
    split
    · exact z v
    exact le_rfl
  · intro v x a j _
    by_cases b : x = fun _ => v
    · subst x; exact g v
    simp [diagonalBill,b] at a
  · simp [diagonalBill,← sum_mul,Law.total]
  intro S hs x
  have b := card_le_card hs
  rw [Law.total,one_mul]
  refine ⟨?_,fun v => diagonal_bill S x v _ ((p 1).nn _) (m v _ b)⟩
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp only [h,diagonal_pin,onSet,notMem_empty,false_implies,implies_true,ite_true,
      card_empty,pow_zero,one_mul,leafPrior,prod_empty]
    exact t
  rw [sum_eq_single (x j)]
  · simpa only [one_mul] using diagonal_bill S x (x j) S.card
      (β:=p 0) (w:=w) (P:=P) zero_le_one (by rw [one_mul]; exact l _ _ b)
  · intro v _ h
    rw [diagonal_pin,if_neg (fun a => h (a j hj))]
  simp

end FormalResearch.Discrete.Paths.Fan
