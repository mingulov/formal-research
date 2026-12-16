import FormalResearch.Discrete.FanOverlapExtract

/-!
# A central law gives the full simultaneous cylinder bound
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

variable {F : (I → V) → V → V → ℝ}

theorem overlap_leaf_cost (d : S.card ≤ a) (h : 1 ≤ a) (hp : 0 < P)
    (v : 0 < θ) (l : θ ≤ 1/2) {y : V}
    (g : overlapCut θ P a (brushCol R (p 1) y))
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(S ∩ T 1).card * (block (brushPinned p T z 1)).av (overlapLeaf p R S y) ≤ 2 :=
  overlap_ray_pay (fun x => brush_mark_nn R x y) (fun x => brush_mark_one R x y)
    (overlap_positive h v l hp g)
    (fun _ b => overlap_power h v l hp g (b.trans d)) hp T z

theorem overlap_weight_pay (r : OverlapRows A i j U W) (hp : 0 < P)
    (v : 0 < θ) (l : θ ≤ 1/2) (u : OverlapCarrier p R θ P i j U W F C)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^Paths.price (paths A) T *
      overlapAvg (brushPinned p T z) i j (overlapWeight p R U W F) ≤ 4*C := by
  let q := brushPinned p T z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.pay T z) (by norm_num : (0:ℝ) ≤ 4))
  rw [overlap_price r,pow_add,pow_add]
  unfold overlapAvg
  simp only [← Law.av_scale]
  apply Law.av_le
  intro y
  apply Law.av_le
  intro w
  simp only [Law.av_scale]
  rw [overlap_extract u]
  rcases overlap_active_pair u (q 1) y w with g|⟨g,k⟩
  · change _ * ((block (q 1)).av _ * _ * _) ≤ _ * (_ * (block (q 1)).av _)
    rw [g,zero_mul,zero_mul,mul_zero,mul_zero,mul_zero]
  have n : 1 ≤ U.card := r.shared.trans (card_le_card inter_subset_left)
  have a := overlap_leaf_cost (S:=U \ W) (card_le_card sdiff_subset) n hp v l g T z
  have b := overlap_leaf_cost (S:=W \ U) (card_le_card sdiff_subset) (n.trans r.size) hp v l k T z
  have d := mul_le_mul a b (mul_nonneg (pow_nonneg hp.le _)
      (av_nn _ (fun _ => overlap_leaf_nn ..))) (by norm_num)
  have t := mul_le_mul_of_nonneg_left d (mul_nonneg
    (pow_nonneg hp.le (overlapBill i j U W T)) (av_nn (block (q 1)) (fun x => u.nn x y w)))
  unfold q at t
  linarith only [t]

theorem overlap_build (r : OverlapRows A i j U W) (hp : 0 < P)
    (e : Paths.density p R = P) (v : 0 < θ) (l : θ ≤ 1/2)
    (u : OverlapCarrier p R θ P i j U W F C) : Atomic A p R (4*C) := by
  let G := overlapWeight p R U W F
  have m : (Paths.prior p).av (fun z => G (z 1) (z 0 i) (z 0 j)) = 1 :=
    (overlap_pair_avg (fun k _ => p k) r.separate G).trans (overlap_weight_full r hp v l u)
  refine brush_tilt (F:=fun z => G (z 1) (z 0 i) (z 0 j))
    (fun _ => overlap_nn u _ _ _) (fun _ => overlap_weight_support r u)
    (m.symm ▸ zero_lt_one) ?_
  intro T z
  rw [e,m,mul_one,overlap_pair_avg _ r.separate G]
  exact overlap_weight_pay r hp v l u T z

end FormalResearch.Discrete.Paths.Fan
