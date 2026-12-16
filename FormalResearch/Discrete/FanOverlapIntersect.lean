import FormalResearch.Discrete.FanOverlapFilter

/-!
# At high density the two neighbourhoods have a large intersection
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

variable {d f : ℝ}

theorem overlap_intersect (ht : 1 ≤ t) (nx : 0 < x) (vx : x < 1)
    (e : Q*(2-x) = 1) (g : x^t = δ) (pq : Q ≤ P) (hp : 0 < P)
    (a₁ : overlapCut (δ/4) P t d) (b₁ : overlapCut (δ/4) P t f) {r : ℝ}
    (z : d+f-1 ≤ r) :
    overlapCut (1/2) (P*x) t r := by
  have n : (0:ℝ) < t := by positivity
  have u : δ ≤ x := by simpa only [pow_one,g] using pow_le_pow_of_le_one nx.le vx.le ht
  have l := mul_le_mul_of_nonneg_right pq (show 0 ≤ 2-x by linarith)
  have b := mul_le_mul_of_nonneg_left u (show 0 ≤ P*(t:ℝ)⁻¹ by positivity)
  unfold overlapCut at a₁ b₁ ⊢
  simp only [div_eq_mul_inv] at a₁ b₁ ⊢
  linarith only [a₁,b₁,b,z,l,e]

def overlapPair (R : (Fin 2 → V) → Prop) (y z v : V) := brushMark R v y * brushMark R v z

omit [Fintype V] in
theorem overlap_pair_bounds (R : (Fin 2 → V) → Prop) (y z v : V) :
    0 ≤ overlapPair R y z v ∧ overlapPair R y z v ≤ 1 :=
  ⟨mul_nonneg (brush_mark_nn ..) (brush_mark_nn ..),
    (mul_le_of_le_one_right (brush_mark_nn ..) (brush_mark_one ..)).trans (brush_mark_one ..)⟩

theorem overlap_pair_floor (R : (Fin 2 → V) → Prop) (q : Law V) (y z : V) :
    brushCol R q y + brushCol R q z - 1 ≤ q.av (overlapPair R y z) := by
  have m : q.av (fun v => brushMark R v y + brushMark R v z - 1) ≤ q.av (overlapPair R y z) := by
    apply Law.av_le
    intro v
    unfold overlapPair
    linarith only [mul_nonneg (sub_nonneg.mpr (brush_mark_one R v y))
      (sub_nonneg.mpr (brush_mark_one R v z))]
  rw [Law.av_sub,Law.av_add,Law.av_const] at m
  exact m

theorem overlap_pair_price (ht : 1 ≤ t) (ta : t ≤ a) (ab : a ≤ b) (w : 0 < δ)
    (nx : 0 < x) (vx : x < 1) (e : Q*(2-x) = 1) (g : x^t = δ) (pq : Q ≤ P)
    (hp : 0 < P) {y z : V}
    (a₁ : overlapCut (δ/4) P a (brushCol R (p 1) y))
    (b₁ : overlapCut (δ/4) P b (brushCol R (p 1) z)) :
    0 < (p 1).av (overlapPair R y z) ∧
      ∀ k ≤ t, P^k ≤ 2/δ * (p 1).av (overlapPair R y z)^k := by
  have d := overlap_intersect ht nx vx e g pq hp
    (overlap_relax ht ta (by positivity) hp a₁)
    (overlap_relax ht (ta.trans ab) (by positivity) hp b₁)
    (overlap_pair_floor R (p 1) y z)
  refine ⟨overlap_positive ht (by norm_num) le_rfl (by positivity) d,?_⟩
  intro k hk
  rw [div_mul_eq_mul_div,le_div_iff₀ w,← g]
  have r := overlap_power ht (by norm_num) le_rfl (by positivity) d hk
  rw [mul_pow] at r
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one nx.le vx.le hk)
    (pow_nonneg hp.le k)).trans r

end FormalResearch.Discrete.Paths.Fan
