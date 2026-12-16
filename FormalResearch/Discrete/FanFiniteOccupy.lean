import FormalResearch.Discrete.FanClusterFour

/-!
# Exposing a new label in a weighted occupancy moment
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} {v : ℝ}

def finiteRead (G : V → Prop) (f : V → Fin m) (v : ℝ)
    (S : Finset I) (x : I → V) :=
  if ∀ i ∈ S, G (x i) then v^(S.image (fun i => f (x i))).card else 0

def finiteNext (G : V → Prop) (f : V → Fin m) (v : ℝ)
    (B : Finset (Fin m)) (y : V) :=
  if G y then if f y ∈ B then (1:ℝ) else v else 0

omit [Fintype V] in
theorem finite_read_nn (G : V → Prop) (f : V → Fin m) (n : 0 ≤ v)
    (S : Finset I) (x : I → V) : 0 ≤ finiteRead G f v S x := by
  unfold finiteRead
  split <;> positivity

omit [Fintype V] in
theorem finite_read_step (G : V → Prop) (f : V → Fin m) (v : ℝ)
    (u : i ∉ S) (x y : I → V) :
    finiteRead G f v (insert i S) (splice {i} x y) =
      finiteRead G f v S x * finiteNext G f v (S.image fun k => f (x k)) (y i) := by
  have g (k) (h : k ∈ S) : splice {i} x y k = x k := by
    simp [splice,show k ≠ i from fun e => u (e ▸ h)]
  have h : S.image (fun k => f (splice {i} x y k)) = S.image (fun k => f (x k)) :=
    image_congr fun k hk => by rw [g k hk]
  have w : (∀ k ∈ S, G (splice {i} x y k)) ↔ (∀ k ∈ S, G (x k)) :=
    forall_congr' fun k => forall_congr' fun hk => by rw [g k hk]
  unfold finiteRead finiteNext
  simp only [image_insert,h,forall_mem_insert,w,show splice {i} x y i = y i by simp [splice]]
  by_cases t : ∀ k ∈ S, G (x k)
  · by_cases l : G (y i)
    · rw [if_pos ⟨l,t⟩,if_pos t,if_pos l]
      by_cases b : f (y i) ∈ S.image (fun k => f (x k))
      · rw [insert_eq_of_mem b,if_pos b,mul_one]
      rw [card_insert_of_notMem b,pow_succ,if_neg b]
    simp [l]
  rw [if_neg t,zero_mul,if_neg (fun a => t a.2)]

theorem finite_next_avg (q : Law V) (G : V → Prop) (f : V → Fin m) (n : 0 ≤ v)
    (r : ∀ B : Finset (Fin m), q.mass (fun y => G y ∧ f y ∈ B) ≤ q.mass G * ((B.card:ℝ)/m))
    (B : Finset (Fin m)) (u : B.card ≤ a) :
    q.av (finiteNext G f v B) ≤ q.mass G * (v+(a:ℝ)/m) := by
  have z : (B.card:ℝ)/m ≤ (a:ℝ)/m :=
    div_le_div_of_nonneg_right (by exact_mod_cast u) (by positivity)
  rw [mul_add,mul_comm _ v]
  refine le_trans ?_ (add_le_add_right ((r B).trans (mul_le_mul_of_nonneg_left z
    (q.mass_nonneg _))) _)
  rw [Law.mass,Law.mass,← Law.av_scale,← Law.av_add]
  apply Law.av_le
  intro y
  by_cases l : G y <;> by_cases h : f y ∈ B <;> simp [finiteNext,l,h,n]

end FormalResearch.Discrete.Paths.Fan
