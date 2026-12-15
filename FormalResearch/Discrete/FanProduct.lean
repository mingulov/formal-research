import FormalResearch.Discrete.FanRows

/-!
# Paying only for active coordinates

Product cylinders multiply the one-slot guarantees. A further
conditioning on a common good event pays its probability only once.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def onSet (s : Finset I) (a x : I → V) := ∀ i ∈ s, x i = a i

theorem onSet_prob (p : I → Law V) (s : Finset I) (a : I → V) :
    (block p).mass (onSet s a) = ∏ i ∈ s, (p i).p (a i) := by
  let f (i : I) (z : V) := i ∈ s → z = a i
  refine (block_mass p f).trans ?_
  rw [← prod_subset (subset_univ s) (f:=fun i => (p i).mass (f i)) ?_]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies,Law.mass_single]
  · intro i _ h
    simp [f,h,Law.mass,Law.av_const]

theorem onSet_cap (p : Law V) (t : I → Law V) (w : I → ℕ)
    (J : Finset I) {P L : ℝ} (pos : 0 < P) (cost : 1 ≤ L)
    (cap : ∀ i x, P^(w i) * (t i).p x ≤ (if i ∈ J then L else 1) * p.p x)
    (s : Finset I) (a : I → V) :
    P^(∑ i ∈ s, w i) * (block t).mass (onSet s a) ≤ L^J.card * ∏ i ∈ s, p.p (a i) := by
  rw [onSet_prob,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  calc
    _ ≤ ∏ i ∈ s, (if i ∈ J then L else 1) * p.p (a i) :=
      Finset.prod_le_prod (fun i _ => mul_nonneg (pow_nonneg pos.le _) ((t i).nn _))
        (fun i _ => cap i _)
    _ ≤ _ := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ cost
        (card_le_card (fun i hi => (mem_filter.mp hi).2)))
        (prod_nonneg fun _ _ => p.nn _)

theorem conditional_cap {X : Type} [Fintype X] (q : Law X) {B : X → Prop}
    (j : ℕ) (b : (1/2:ℝ)^j ≤ q.mass B) (H : X → Prop) :
    (restrictLaw q B).mass H ≤ 2^j * q.mass H := by
  have n : 0 < q.mass B := (by positivity : 0 < (1/2:ℝ)^j).trans_le b
  have g : (1/2:ℝ)^j * (restrictLaw q B).mass H ≤ q.mass H := by
    refine (mul_le_mul_of_nonneg_right b (Law.mass_nonneg _ _)).trans ?_
    rw [restrict_mass q n]
    exact q.mass_le fun x h => h.2
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at g
  exact g

def joint (μ : Law (I → V)) (v : (I → V) → Law (I → V)) :=
  (draw μ v).map fun z => sides z.1 z.2

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem pin_pair (T : Scope 2 I) (a : Assignment 2 I V) (x y : I → V) :
    pin T a (sides x y) ↔ onSet (T 1) (a 1) x ∧ onSet (T 0) (a 0) y := by
  refine ⟨fun h => ⟨h 1,h 0⟩,?_⟩
  intro h j
  fin_cases j
  · exact h.2
  · exact h.1

theorem joint_pin (μ : Law (I → V)) (v : (I → V) → Law (I → V))
    (T : Scope 2 I) (a : Assignment 2 I V) :
    (joint μ v).mass (pin T a) =
      μ.av (fun x => if onSet (T 1) (a 1) x then (v x).mass (onSet (T 0) (a 0)) else 0) := by
  rw [joint,Law.mass_map,Law.mass,draw_av]
  apply μ.av_congr
  intro x _
  by_cases h : onSet (T 1) (a 1) x <;> simp [pin_pair,h,Law.mass,Law.av_const]

theorem joint_conditional (μ : Law (I → V)) (v : (I → V) → Law (I → V))
    (T : Scope 2 I) (a : Assignment 2 I V) {Q Z : ℝ}
    (step : ∀ x, 0 < μ.p x → Q * (v x).mass (onSet (T 0) (a 0)) ≤ Z) :
    Q * (joint μ v).mass (pin T a) ≤ Z * μ.mass (onSet (T 1) (a 1)) := by
  rw [joint_pin,Law.mass,← μ.av_scale,← μ.av_scale]
  apply av_support_le
  intro x hx
  by_cases h : onSet (T 1) (a 1) x <;> simp [h,step x hx]

theorem joint_cap (μ : Law (I → V)) (v : (I → V) → Law (I → V))
    (p : Fin 2 → Law V) (w : Assignment 2 I ℕ) {P C D : ℝ} (hp : 0 < P) (dn : 0 ≤ D)
    (first : ∀ s a, P^(∑ i ∈ s, w 1 i) * μ.mass (onSet s a) ≤ C * ∏ i ∈ s, (p 1).p (a i))
    (last : ∀ x, 0 < μ.p x → ∀ s a, P^(∑ i ∈ s, w 0 i) * (v x).mass (onSet s a) ≤
      D * ∏ i ∈ s, (p 0).p (a i))
    (T : Scope 2 I) (a : Assignment 2 I V) :
    P^Paths.price w T * (joint μ v).mass (pin T a) ≤ (C*D) * (Paths.prior p).mass (pin T a) := by
  have n : 0 ≤ D * ∏ i ∈ T 0, (p 0).p (a 0 i) := mul_nonneg dn
    (prod_nonneg fun _ _ => Law.nn _ _)
  have f := joint_conditional μ v T a (fun x hx => last x hx _ _)
  rw [Paths.price,Fin.sum_univ_two,pow_add,mul_comm (P^_),mul_assoc,pin_mass,Fin.prod_univ_two]
  refine (mul_le_mul_of_nonneg_left f (pow_nonneg hp.le _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (first _ _) n).trans_eq (by ring)

end FormalResearch.Discrete.Paths.Fan
