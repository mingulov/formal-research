import FormalResearch.Discrete.FanOverlapFactor

/-!
# Conditional leaf draws and deletion under arbitrary earlier pins
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapProd (S : Finset I) (f : V → ℝ) (x : I → V) := ∏ i ∈ S, f (x i)

def overlapRay (S : Finset I) (q : Law V) (f : V → ℝ) (x : I → V) :=
  overlapProd S f x / (q.av f)^S.card

variable {f : V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem overlap_prod_nn (h : ∀ x, 0 ≤ f x) (S : Finset I) (x : I → V) :
    0 ≤ overlapProd S f x := prod_nonneg fun _ _ => h _

omit [Fintype I] [DecidableEq I] in
theorem overlap_ray_nn (h : ∀ x, 0 ≤ f x) (S : Finset I) (q : Law V) (x : I → V) :
    0 ≤ overlapRay S q f x :=
  div_nonneg (overlap_prod_nn h S x) (pow_nonneg (av_nn _ h) _)

omit [Fintype I] [DecidableEq I] in
theorem overlap_ray_active (q : Law V) (x : I → V) (h : 0 < overlapRay S q f x)
    (i : I) (hi : i ∈ S) : f (x i) ≠ 0 := by
  intro e
  have m : overlapProd S f x = 0 := prod_eq_zero hi e
  simp [overlapRay,m] at h

theorem overlap_prod_avg (q : I → Law V) (S : Finset I) (f : V → ℝ) :
    (block q).av (overlapProd S f) = ∏ i ∈ S, (q i).av f := by
  let g (i : I) := if i ∈ S then f else fun _ => (1:ℝ)
  have e : overlapProd S f = fun x => ∏ i, g i (x i) := by
    funext x
    rw [← prod_subset (subset_univ S) (by intro i _ n; simp [g,n])]
    exact prod_congr rfl fun i hi => by simp [g,hi]
  rw [e,block_av,← prod_subset (subset_univ S) (by intro i _ n; simp [g,n,Law.av_const])]
  exact prod_congr rfl fun i hi => by simp [g,hi]

theorem overlap_ray_full (q : Law V) (S : Finset I) (hf : 0 < q.av f) :
    (iid I q).av (overlapRay S q f) = 1 := by
  unfold overlapRay
  simp only [iid,div_eq_inv_mul,Law.av_scale,overlap_prod_avg,prod_const,
    inv_mul_cancel₀ (pow_pos hf S.card).ne']

theorem overlap_prod_bound (p : Fin 2 → Law V) (S : Finset I) (n : ∀ x, 0 ≤ f x)
    (l : ∀ x, f x ≤ 1) (T : Scope 2 I) (z : Assignment 2 I V) :
    (block (brushPinned p T z 1)).av (overlapProd S f) ≤
      (p 1).av f ^ (S.card-(S ∩ T 1).card) := by
  let J := S ∩ T 1
  have e : J ⊆ S := inter_subset_left
  rw [overlap_prod_avg,← prod_sdiff e,← card_sdiff_of_subset e]
  have g : (∏ i ∈ S \ J, (brushPinned p T z 1 i).av f) = (p 1).av f ^ (S \ J).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    simp [brushPinned,show i ∉ T 1 from fun w => v (mem_inter.mpr ⟨u,w⟩)]
  rw [g]
  exact mul_le_of_le_one_right (pow_nonneg (av_nn _ n) _)
    (prod_le_one (fun _ _ => av_nn _ n) (fun _ _ => Law.av_bound _ l))

theorem overlap_ray_pay (n : ∀ x, 0 ≤ f x) (l : ∀ x, f x ≤ 1)
    (a : 0 < (p 1).av f) (h : ∀ k ≤ S.card, P^k ≤ C * (p 1).av f ^ k)
    (hp : 0 < P) (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(S ∩ T 1).card * (block (brushPinned p T z 1)).av (overlapRay S (p 1) f) ≤ C := by
  have b : (S ∩ T 1).card ≤ S.card := card_le_card inter_subset_left
  unfold overlapRay
  simp only [div_eq_inv_mul,Law.av_scale]
  rw [mul_left_comm,inv_mul_le_iff₀ (pow_pos a _)]
  refine (mul_le_mul (h _ b) (overlap_prod_bound p S n l T z)
    (av_nn _ (overlap_prod_nn n S)) ((pow_nonneg hp.le _).trans (h _ b))).trans_eq ?_
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le b,mul_comm]

end FormalResearch.Discrete.Paths.Fan
