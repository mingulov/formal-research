import FormalResearch.Discrete.FanMandatory

/-!
# Simultaneous pin guarantees for a single redraw

For a general pin, one-coordinate comparisons imply the full
product comparison. If the redraw cannot match any pinned value,
there is an additional discount linear in the number of pins.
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


theorem mandatory_cap (hp : 0 < P) (n : 0 ≤ a) (t : J.card*a ≤ 1) (g : S ⊆ J)
    (base : ∀ v, P * γ.p v ≤ β.p v)
    (step : ∀ v, P * (γ.p v + a*(ν.p v-γ.p v)) ≤ β.p v) (x : I → V) :
    P^S.card * (mandatory J γ ν n t).mass (onSet S x) ≤ ∏ i ∈ S, β.p (x i) := by
  rw [mul_comm,← le_div_iff₀ (pow_pos hp _),mandatory_pin n t g]
  have z : (∏ i ∈ S, β.p (x i)) / P^S.card = ∏ i ∈ S, β.p (x i)/P := by
    rw [prod_div_distrib,prod_const]
  rw [z]
  exact boost_product S (fun i => γ.p (x i)) (fun i => ν.p (x i)) (fun i => β.p (x i)/P)
    (fun i => γ.nn _) (fun i => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact base _))
    (fun i _ => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact step _))

theorem mandatory_discount (hp : 0 < P) (n : 0 ≤ a) (t : J.card*a ≤ 1) (g : S ⊆ J)
    (base : ∀ v, P * γ.p v ≤ β.p v) (x : I → V) (out : ∀ i ∈ S, ν.p (x i) = 0) :
    P^S.card * (mandatory J γ ν n t).mass (onSet S x) ≤
      (1-S.card*a) * ∏ i ∈ S, β.p (x i) := by
  rw [mandatory_pin n t g]
  have z (i : I) (hi : i ∈ S) :
      (ν.p (x i)-γ.p (x i))*(∏ j ∈ S.erase i, γ.p (x j)) = -(∏ i ∈ S, γ.p (x i)) := by
    rw [out i hi,zero_sub,neg_mul,mul_prod_erase S (fun j => γ.p (x j)) hi]
  have r : 0 ≤ 1-S.card*a := sub_nonneg.mpr (le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card g)) n) t)
  rw [sum_congr rfl z,sum_const,nsmul_eq_mul]
  have b : P^S.card * (∏ i ∈ S, γ.p (x i)) ≤ ∏ i ∈ S, β.p (x i) := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => mul_nonneg hp.le (γ.nn _)) (fun _ _ => base _)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left b r)

theorem mandatory_support (n : 0 ≤ a) (t : J.card*a ≤ 1)
    (x : I → V) (g : 0 < (mandatory J γ ν n t).p x) (i : I) :
    0 < γ.p (x i) ∨ 0 < ν.p (x i) := by
  by_contra! h
  have e := le_antisymm h.1 (γ.nn _)
  have f := le_antisymm h.2 (ν.nn _)
  have z : (iid I γ).p x = 0 := prod_eq_zero (s:=univ) (f:=fun i => γ.p (x i)) (mem_univ i) e
  have y (j : I) : (changed j γ ν).p x = 0 := by
    exact prod_eq_zero (s:=univ) (f:=fun i => (if i = j then ν else γ).p (x i)) (mem_univ i)
      (by split <;> assumption)
  simp only [mandatory,z,y,mul_zero,sum_const_zero,add_zero,lt_self_iff_false] at g

end FormalResearch.Discrete.Paths.Fan
