import FormalResearch.Discrete.FanRampPin

/-!
# Refilling high rows after any feasible assignment law

Replace the entire high part by independent conditional offers.
Only leaf-only pins see both parts, so a discount on the low
part pays their total contribution.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {a A : ℝ}

def lowShare (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (i : I)
    (ν : Law (Assignment 2 I V)) :=
  ∑ v, if rowMass p R v < P then centerProb ν i v else 0

theorem restore_prepaid (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W)
    (u : ∀ z, 0 < ν.p z → fits D R z) (t : AcceptsBudget D p P W ν)
    (z : 0 ≤ A) (l : A ≤ 1) (f : P*A = surviving p R P) :
    Prepaid (p 0) (fun v y => hit R y v) J P (A+(1-A)*W*lowShare p R P i ν) (p 1).p := by
  let G (v y : V) := hit R y v
  let b := rowMass p R
  let σ (v : V) := iid I (restrictLaw (p 0) (G v))
  let H := highWeight (p 1) b P
  let L (v : V) := (1-A)*(P*W)*(if b v < P then centerProb ν i v else 0)
  have w := sub_nonneg.mpr l
  have n (v : V) : 0 ≤ centerProb ν i v := Law.mass_nonneg _ _
  have g : GoodBatch J G H σ := by
    intro v
    unfold H highWeight
    split
    next y => exact ⟨(p 1).nn _,fun _ => (direct_row (β:=p 0) (H:=G v) hp y J).1⟩
    simp
  have k : GoodBatch J G L (rowLaw ν i) := by
    intro v
    unfold L
    split
    next y =>
      have m := mul_nonneg w (mul_nonneg hp.le h.le)
      exact ⟨mul_nonneg m (n v),fun a => conditional_support r u v (pos_of_mul_pos_right a m)⟩
    simp
  have q : ∑ v, H v = P*A := f.symm
  apply matrix_prepaid hp g k
  · rw [q]
    unfold L lowShare b
    rw [← mul_sum]
    exact le_of_eq (by ring)
  intro S hs x
  obtain ⟨a,c⟩ := conditional_fees r h t hs x
  let B := leafPrior (p 0) S x
  have m (v : V) : H v * leafCost P (σ v) S x ≤ H v * B := by
    unfold H highWeight
    split
    next y => exact mul_le_mul_of_nonneg_left ((direct_row (β:=p 0) (H:=G v) hp y J).2 S x) ((p 1).nn v)
    simp
  have j (v : V) : L v * leafCost P (rowLaw ν i v) S x ≤
      (1-A)*(P*W)*(P^S.card * ν.mass (jointTest i v S x)) := by
    unfold L
    split
    · rw [leafCost,mul_assoc,mul_left_comm (centerProb _ _ _),conditional_pin]
    rw [mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg w (mul_nonneg hp.le h.le))
      (mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _))
  constructor
  · intro v
    rcases le_or_gt P (b v) with e|e
    · have y := m v
      simpa only [H,L,highWeight,if_pos e,if_neg (not_lt.mpr e),mul_zero,zero_mul,add_zero] using y
    have y : H v = 0 := if_neg (not_le.mpr e)
    rw [y,zero_mul,zero_add]
    refine (j v).trans ?_
    rw [mul_assoc (1-A)]
    exact (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hp.le h.le)
      (mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _))) (sub_le_self 1 z)).trans (c v)
  have b₁ := sum_le_sum (s:=univ) (fun v _ => m v)
  have b₂ := sum_le_sum (s:=univ) (fun v _ => j v)
  rw [← sum_mul,q] at b₁
  rw [← mul_sum,← mul_sum,conditional_total,mul_assoc (1-A),mul_assoc P] at b₂
  rw [sum_add_distrib]
  refine (add_le_add b₁ (b₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a hp.le) w))).trans_eq ?_
  unfold B
  ring

end FormalResearch.Discrete.Paths.Fan
