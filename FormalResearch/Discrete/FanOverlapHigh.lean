import FormalResearch.Discrete.FanOverlapWide

/-!
# The high-density sampler and all mixed pins
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem overlap_wide_inside (r : OverlapRows A i j U W) (hp : 0 < P) (w : 0 < δ)
    (nx : 0 < x) (vx : x < 1) (e : Q*(2-x) = 1) (g : x^(U ∩ W).card = δ)
    (pq : Q ≤ P) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (y z : V) (T : Scope 2 I) (v : Assignment 2 I V) :
    let m := overlapSelect p R (δ/4) P U.card y * overlapSelect p R (δ/4) P W.card z
    let f := fun u => overlapWide p R (δ/4) P U W u y z
    (iid I (p 1)).av f = m ∧
    P^((U ∩ W) ∩ T 1).card * (block (brushPinned p T v 1)).av f ≤ 2/δ*m := by
  intro m f
  have s : 0 ≤ m := mul_nonneg (overlap_filter_nn ..) (overlap_filter_nn ..)
  have h (q : Law (I → V)) :
      q.av f = m * q.av (overlapRay (U ∩ W) (p 1) (overlapPair R y z)) :=
    Law.av_scale _ _ _
  rw [h,h]
  rcases s.eq_or_lt with u|u
  · simp [← u]
  obtain ⟨a,b⟩ := (strict_mul (overlap_filter_nn ..) (overlap_filter_nn ..)).mp u
  have s₁ := overlap_filter_active a
  have s₂ := overlap_filter_active b
  obtain ⟨k,l⟩ := overlap_pair_price (p:=p) (R:=R) (y:=y) (z:=z) r.shared
    (card_le_card inter_subset_left) r.size w nx vx e g pq hp
    s₁ s₂
  rw [overlap_ray_full _ _ k,mul_one,mul_left_comm,mul_comm (2/δ)]
  exact ⟨rfl,mul_le_mul_of_nonneg_left (overlap_ray_pay
    (fun _ => (overlap_pair_bounds ..).1) (fun _ => (overlap_pair_bounds ..).2) k l hp T v) s⟩

theorem overlap_high_sampler (r : OverlapRows A i j U W) (hp : 0 < P) (w : 0 < δ)
    (l : δ < 1) (nx : 0 < x) (vx : x < 1) (e : Q*(2-x) = 1)
    (g : x^(U ∩ W).card = δ) (pq : Q ≤ P) (d : Paths.density p R = P) :
    Atomic A p R (4 * (2/δ * ((δ/4)⁻¹)^2)) := by
  have n : 1 ≤ U.card := r.shared.trans (card_le_card inter_subset_left)
  have m := n.trans r.size
  have h : 0 < δ/4 := by positivity
  have k : δ/4 ≤ 1/2 := by linarith
  refine overlap_build r hp d h k
    (F:=overlapWide p R (δ/4) P U W) ⟨overlap_wide_nn _ _ _ _ _ _,overlap_wide_site _ _ _ _ _ _,
      overlap_wide_support _ _ _ _ _ _,?_,?_⟩
  · obtain ⟨z,_⟩ := (Paths.prior p (I:=I)).exists_pos
    have a (y t) := (overlap_wide_inside r hp w nx vx e g pq p R y t (fun _ => ∅) z).1
    change (p 0).av (fun y => (p 0).av (fun t =>
      (iid I (p 1)).av (fun u => overlapWide p R (δ/4) P U W u y t))) = _
    simp_rw [a]
    rw [overlap_product_avg,overlap_select_full n h k hp d,overlap_select_full m h k hp d,mul_one]
  intro T z
  have a := overlap_filter_pay _ hp h (by linarith) (overlap_rich n h k hp d) i T z
  have b := overlap_filter_pay _ hp h (by linarith) (overlap_rich m h k hp d) j T z
  have c := overlap_pair_pay (U:=U) (W:=W) p T z hp h a b (fun _ => overlap_filter_nn ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2/δ))
  rw [overlapBill,pow_add,mul_assoc,mul_left_comm (2/δ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold overlapAvg
  rw [← Law.av_scale,← Law.av_scale]
  apply Law.av_le
  intro y
  rw [← Law.av_scale,← Law.av_scale]
  exact Law.av_le _ fun t => (overlap_wide_inside r hp w nx vx e g pq p R y t T z).2

end FormalResearch.Discrete.Paths.Fan
