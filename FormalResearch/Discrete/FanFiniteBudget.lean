import FormalResearch.Discrete.FanFiniteOccupy

/-!
# A moment bound for the number of distinct labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {v : ℝ}

omit [NeZero m] in
/-- Exposing an index costs v if new, and at most a/m in
conditional probability if old. This handles weighted collisions
without discarding the entire collision event. -/
theorem finite_occupancy (q : Law V) (G : V → Prop) (f : V → Fin m) (n : 0 ≤ v)
    (r : ∀ B : Finset (Fin m), q.mass (fun y => G y ∧ f y ∈ B) ≤ q.mass G * ((B.card:ℝ)/m))
    (S : Finset I) (u : S.card ≤ a) :
    (iid I q).av (finiteRead G f v S) ≤ (q.mass G * (v+(a:ℝ)/m))^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    unfold finiteRead
    simp [Law.av_const]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at u ⊢
    have k : S.card ≤ a := by omega
    have t := ih k
    let c := q.mass G * (v+(a:ℝ)/m)
    have h : 0 ≤ c := mul_nonneg (q.mass_nonneg _) (by positivity)
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t h)
    rw [← Law.av_scale,← refresh_average q {i}]
    apply Law.av_le
    intro x
    unfold refresh
    simp_rw [finite_read_step G f v hi x]
    rw [Law.av_scale,iid_av,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (finite_next_avg q G f n r _ (card_image_le.trans k)) (finite_read_nn G f n S x)

theorem finite_uniform (B : Finset (Fin m)) :
    (uniform (Fin m)).mass (fun y => y ∈ B) = (B.card:ℝ)/m := by
  unfold Law.mass Law.av
  simp [uniform,div_eq_mul_inv,mul_comm]

theorem finite_product {X : Type} [Fintype X] (q : Law X) (G : X → Prop)
    (B : Finset (Fin m)) :
    (q.independent (uniform (Fin m))).mass (fun y => G y.1 ∧ y.2 ∈ B) =
      q.mass G * ((B.card:ℝ)/m) := by
  rw [Law.independent_mass,mul_comm,Law.mass,← Law.av_scale]
  apply Law.av_congr
  intro x _
  by_cases h : G x
  · simpa [h] using finite_uniform B
  simp [h,Law.mass,Law.av_const]

end FormalResearch.Discrete.Paths.Fan
