import FormalResearch.Discrete.FanCrossRows

/-!
# Paying all rows from a single binary target

Split the earlier law at the prescribed density. Equal-degree letters
can be paid directly; all others are paired using the mean equality.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


theorem paidBy_all {φ : V → ℝ} (pair : Across β G J P φ)
    (flat : ∀ i, β.mass (G i) = P → ∀ {a : ℝ}, 0 ≤ a → PaidBy β G J P φ (rowFee i a))
    (w : Law V)
    (e : w.av (fun i => β.mass (G i)) = P) : PaidBy β G J P φ w.p := by
  let h (i : V) := if P < β.mass (G i) then w.p i else 0
  let l (i : V) := if β.mass (G i) < P then w.p i else 0
  let r (i : V) := if β.mass (G i) = P then w.p i else 0
  have split (i : V) : h i + l i + r i = w.p i ∧
      h i*(β.mass (G i)-P) - l i*(P-β.mass (G i)) = w.p i * β.mass (G i) - w.p i*P := by
    rcases lt_trichotomy (β.mass (G i)) P with z|z|z
    · simp [h,l,r,z,z.ne,not_lt.mpr z.le]; ring
    · simp [h,l,r,z]
    · simp [h,l,r,z,z.ne',not_lt.mpr z.le]; ring
  have k : ∑ i, h i*(β.mass (G i)-P) = ∑ i, l i*(P-β.mass (G i)) := by
    rw [← sub_eq_zero,← sum_sub_distrib,sum_congr rfl (fun i _ => (split i).2),
      sum_sub_distrib,← sum_mul,Law.total,one_mul,sub_eq_zero]
    exact e
  have s : PaidBy β G J P φ (h+l) := by
    apply paidBy_cross pair h l _ _ k
    · intro i
      unfold h
      split
      · rename_i hi
        rcases (w.nn i).eq_or_lt with z|z
        · exact Or.inl z.symm
        · exact Or.inr ⟨z,hi⟩
      · exact Or.inl rfl
    · intro i
      unfold l
      split
      · rename_i hi
        rcases (w.nn i).eq_or_lt with z|z
        · exact Or.inl z.symm
        · exact Or.inr ⟨z,hi⟩
      · exact Or.inl rfl
  have t : PaidBy β G J P φ r := by
    rw [← rowFee_sum r]
    apply paidBy_sum
    intro i
    unfold r
    split
    · rename_i z
      exact flat i z (w.nn i)
    · rw [rowFee_zero]
      exact paidBy_zero _ _ _ _ _
  have f : h+l+r = w.p := funext (fun i => (split i).1)
  exact f ▸ paidBy_add s t

theorem prepaid_all (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget J.card P W) (w : Law V)
    (e : w.av (fun i => β.mass (G i)) = P) : Prepaid β G J P W w.p := by
  exact paidBy_all (φ:=fun _ => W)
    (fun i j hi hj {_ _} an bn t => prepaid_pair hd hp pl budget i j hi hj an bn t)
    (fun i z {_} an => prepaid_flat hp pl budget.1 i z an) w e

end FormalResearch.Discrete.Paths.Fan
