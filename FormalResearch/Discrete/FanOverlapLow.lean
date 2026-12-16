import FormalResearch.Discrete.FanOverlapNarrow

/-!
# The low-density sampler and all mixed pins
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

variable {α : ℝ}

theorem overlap_next_pay (ab : U.card ≤ W.card) (hp : 0 < P) (pl : P ≤ 1)
    (n : 0 < α) (l : α ≤ 1) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ : ℝ) (S : Finset I) (u : I → V) (i j : I) (T : Scope 2 I) (z : Assignment 2 I V) :
    let q := brushPinned p T z
    P^((if i ∈ T 0 then U.card else 0) + (if j ∈ T 0 then W.card else 0)) *
      (q 0 i).av (fun y => (q 0 j).av (fun v =>
        overlapNarrow p R θ P α U.card W.card S u y v)) ≤
      (α⁻¹)^2 * overlapStart p R θ P α U.card W.card S u := by
  intro q
  have t := overlap_start_nn p R θ P α U.card W.card S u
  rcases t.eq_or_lt with a|a
  · simp [overlapNarrow,← a,Law.av_const]
  have v := overlap_start_bound a
  have d := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le pl ab) n.le).trans v
  have b := overlap_filter_pay _ hp n l v i T z
  have c := overlap_filter_pay _ hp n l d j T z
  have r := overlap_pair_pay (U:=U) (W:=W) p T z hp n b c (fun _ => overlap_filter_nn ..)
  simp only [overlapNarrow,Law.av_scale]
  rw [mul_comm (overlapStart ..),← mul_assoc]
  simp only [Law.av_scale] at r
  exact mul_le_mul_of_nonneg_right r t

theorem overlap_narrow_pay (r : OverlapRows A i j U W)
    (w : 0 < θ) (s : θ ≤ 1/2) (hp : 0 < P) (pl : P ≤ 1) (n : 0 < α) (l : α ≤ 1)
    (h : 2*α*P^U.card ≤ overlapMoment p R θ P W.card (U ∩ W).card)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^overlapBill i j U W T * overlapAvg (brushPinned p T z) i j
      (overlapNarrow p R θ P α U.card W.card (U ∩ W)) ≤ 4*(α⁻¹)^2 := by
  have t : (U ∩ W).card ≤ W.card := card_le_card inter_subset_right
  have a := overlap_start_pay (r.shared.trans t) t w s hp n h T z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (sq_nonneg _))
  rw [overlapAvg,overlap_turn,overlapBill,pow_add,mul_comm (P^_) (P^_),mul_assoc,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Law.av_scale,mul_comm _ ((α⁻¹)^2),← Law.av_scale]
  exact Law.av_le _ (fun u => overlap_next_pay r.size hp pl n l p R θ (U ∩ W) u i j T z)

theorem overlap_low_sampler (r : OverlapRows A i j U W) (hp : 0 < P) (pl : P ≤ 1)
    (w : 0 < θ) (l : θ ≤ 1/2) (c : 1 ≤ K) (d : Paths.density p R = P)
    (bnd : (W.card:ℝ)*P^(U.card-(U ∩ W).card) ≤ K*(U ∩ W).card) :
    Atomic A p R (4*(4*((θ/(2*K))⁻¹)^2)) := by
  let α := θ/(2*K)
  have v : 0 < K := zero_lt_one.trans_le c
  have n : 0 < α := by unfold α; positivity
  have u : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [c,l])
  have j₁ : 1 ≤ U.card := r.shared.trans (card_le_card inter_subset_left)
  have h : 2*α*P^U.card ≤ overlapMoment p R θ P W.card (U ∩ W).card := by
    rw [show 2*α = θ/K by unfold α; field_simp]
    exact overlap_supply r.shared (card_le_card inter_subset_left) r.size w l hp d v bnd
  exact overlap_build r hp d w l
    (F:=overlapNarrow p R θ P α U.card W.card (U ∩ W))
    ⟨overlap_narrow_nn _ _ _ _ _ _ _ _,overlap_narrow_site _ _ _ _ _ _ _ _,
      overlap_narrow_support j₁ r.size w hp _ _ _ _,overlap_narrow_full hp n h i j,
      overlap_narrow_pay r w l hp pl n u h⟩

end FormalResearch.Discrete.Paths.Fan
