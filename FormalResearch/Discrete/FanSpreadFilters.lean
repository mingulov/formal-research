import FormalResearch.Discrete.FanSpreadProduct

/-!
# Projections, prices and single overlap of two blocks
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {X Z S' Y H : V → Prop} {x w z y t : ℝ}

def spreadEarlier (U W : Finset I) (i : I) (X Z S' : V → Prop) (k : I) :=
  if k = i then S' else if k ∈ U then X else if k ∈ W then Z else fun _ => True

def spreadLater (J : Finset I) (j : I) (Y H : V → Prop) (k : I) :=
  if k ∈ J then Y else if k = j then H else fun _ => True

def spreadLeft (U W : Finset I) (i : I) (x w z : ℝ) (k : I) :=
  (if k ∈ U then x else 1)*(if k ∈ W then w else 1)*(if k = i then z else 1)

def spreadRight (J : Finset I) (j : I) (y t : ℝ) (k : I) :=
  (if k ∈ J then y else 1)*(if k = j then t else 1)

theorem spread_total (U W J : Finset I) (i j : I) (x w z y t : ℝ) :
    (∏ k, spreadLeft U W i x w z k)*(∏ k, spreadRight J j y t k) =
      (x^U.card*w^W.card*z)*(y^J.card*t) := by
  simp only [spreadLeft,spreadRight,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const]
  simp

omit [Fintype I] in
theorem spread_left_one (U W : Finset I) (i : I) (u : 1 ≤ x) (v : 1 ≤ w)
    (s : 1 ≤ z) (k : I) : 1 ≤ spreadLeft U W i x w z k := by
  unfold spreadLeft
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by split <;> first | assumption | exact le_rfl)
      (by split <;> first | assumption | exact le_rfl))
    (by split <;> first | assumption | exact le_rfl)

omit [Fintype I] in
theorem spread_right_one (J : Finset I) (j : I) (u : 1 ≤ y) (v : 1 ≤ t)
    (k : I) : 1 ≤ spreadRight J j y t k := by
  unfold spreadRight
  exact one_le_mul_of_one_le_of_one_le (by split <;> first | assumption | exact le_rfl)
    (by split <;> first | assumption | exact le_rfl)

theorem spread_left_cap (r : ClusterRows A U W J i j)
    (hp : 0 < P) (pl : P ≤ 1) (u : 1 ≤ x) (v : 1 ≤ w) (s : 1 ≤ z)
    (a : P ≤ x*(p 1).mass X) (b : P ≤ w*(p 1).mass Z) (c : P ≤ z*(p 1).mass S')
    (k : I) : P^(paths A 1 k) ≤ spreadLeft U W i x w z k*(p 1).mass
      (spreadEarlier U W i X Z S' k) := by
  have e (k : I) (h : k ∈ U) : paths A 1 k = 1 := by
    obtain ⟨l,hl⟩ := r.nonempty
    exact active_price (show k ∈ parents A l by rw [cluster_repeats r l hl]; exact h)
  by_cases h : k = i
  · subst k
    obtain ⟨j₁,j₂⟩ := cluster_shared r
    rw [e _ j₁,pow_one,spreadEarlier,if_pos rfl]
    refine c.trans (mul_le_mul_of_nonneg_right ?_ (Law.mass_nonneg _ _))
    simp only [spreadLeft,j₁,j₂,if_true]
    exact le_mul_of_one_le_left (zero_le_one.trans s) (one_le_mul_of_one_le_of_one_le u v)
  rw [spreadEarlier,if_neg h,spreadLeft,if_neg h,mul_one]
  by_cases d : k ∈ U
  · rw [e _ d,pow_one,if_pos d,if_pos d]
    exact a.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans u) (by split <;> first | assumption | exact le_rfl))
      (Law.mass_nonneg _ _))
  rw [if_neg d,if_neg d,one_mul]
  by_cases f : k ∈ W
  · have g := active_price (show k ∈ parents A j by simp [r.rows,r.separate,f])
    rw [g,pow_one,if_pos f,if_pos f]
    exact b
  simp only [f,if_false,Law.mass,if_true,Law.av_const,one_mul]
  exact pow_le_one₀ hp.le pl

end FormalResearch.Discrete.Paths.Fan
