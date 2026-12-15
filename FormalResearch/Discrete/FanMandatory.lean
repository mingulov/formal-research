import FormalResearch.Discrete.FanSlotProduct

/-!
# At most one mandatory redraw

Use an ordinary product law, except that each slot of J has
probability θ of being the unique replacement by ν.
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


def changed (i : I) (γ ν : Law V) : Law (I → V) :=
  block (fun j => if j = i then ν else γ)

def mandatory (J : Finset I) (γ ν : Law V) (n : 0 ≤ a)
    (t : J.card*a ≤ 1) : Law (I → V) where
  p x := (1-J.card*a)*(iid I γ).p x + a*(∑ i ∈ J, (changed i γ ν).p x)
  nn _ := add_nonneg (mul_nonneg (sub_nonneg.mpr t) (Law.nn _ _))
    (mul_nonneg n (sum_nonneg (fun _ _ => Law.nn _ _)))
  total := by
    rw [sum_add_distrib,← mul_sum,Law.total,← mul_sum,sum_comm]
    simp only [Law.total,sum_const,nsmul_eq_mul]
    ring

theorem mandatory_mass (J : Finset I) (γ ν : Law V) (n : 0 ≤ a)
    (t : J.card*a ≤ 1) (D : (I → V) → Prop) :
    (mandatory J γ ν n t).mass D =
      (iid I γ).mass D + a*(∑ i ∈ J, ((changed i γ ν).mass D - (iid I γ).mass D)) := by
  have g : (mandatory J γ ν n t).mass D =
      (1-J.card*a)*(iid I γ).mass D + a*(∑ i ∈ J, (changed i γ ν).mass D) := by
    simp only [Law.mass,Law.av,mandatory,add_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_mul]
    congr 2
    exact sum_comm
  rw [g,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem changed_pin (γ ν : Law V) (S : Finset I) (x : I → V) (i : I) :
    (changed i γ ν).mass (onSet S x) - (iid I γ).mass (onSet S x) =
      if i ∈ S then (ν.p (x i)-γ.p (x i))*∏ j ∈ S.erase i, γ.p (x j) else 0 := by
  rw [changed,iid,onSet_prob,onSet_prob]
  split
  · rename_i h
    rw [← mul_prod_erase _ _ h,if_pos rfl,← mul_prod_erase S (fun j => γ.p (x j)) h,sub_mul]
    have e : (∏ j ∈ S.erase i, (if j = i then ν else γ).p (x j)) =
        ∏ j ∈ S.erase i, γ.p (x j) := by
      exact prod_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1]
    rw [e]
  · rename_i h
    exact sub_eq_zero.mpr (prod_congr rfl (fun j hj => by
      rw [if_neg (show j ≠ i by rintro rfl; contradiction)]))

theorem mandatory_pin (n : 0 ≤ a) (t : J.card*a ≤ 1) (g : S ⊆ J)
    (γ ν : Law V) (x : I → V) :
    (mandatory J γ ν n t).mass (onSet S x) =
      (∏ i ∈ S, γ.p (x i)) + a*(∑ i ∈ S,
        (ν.p (x i)-γ.p (x i))*∏ j ∈ S.erase i, γ.p (x j)) := by
  rw [mandatory_mass]
  simp only [changed_pin,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr g,iid,onSet_prob]

end FormalResearch.Discrete.Paths.Fan
