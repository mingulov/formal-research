import FormalResearch.Discrete.FanOverlapIntersect

/-!
# Choosing the two columns before the shared earlier sites
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapSelect (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (θ P : ℝ) (n : ℕ) :=
  overlapFilter (p 0) (fun y => overlapCut θ P n (brushCol R (p 1) y))

def overlapWide (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (θ P : ℝ)
    (U W : Finset I) (u : I → V) (y z : V) :=
  (overlapSelect p R θ P U.card y * overlapSelect p R θ P W.card z) *
    overlapRay (U ∩ W) (p 1) (overlapPair R y z) u

omit [Fintype I] in
theorem overlap_wide_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (U W : Finset I) (u : I → V) (y z : V) :
    0 ≤ overlapWide p R θ P U W u y z :=
  mul_nonneg (mul_nonneg (overlap_filter_nn ..) (overlap_filter_nn ..))
    (overlap_ray_nn (fun _ => (overlap_pair_bounds ..).1) _ _ _)

omit [Fintype I] in
theorem overlap_wide_site (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (U W : Finset I) (u v : I → V) (y z : V)
    (eq : ∀ k ∈ U ∩ W, u k = v k) :
    overlapWide p R θ P U W u y z = overlapWide p R θ P U W v y z := by
  have h : overlapProd (U ∩ W) (overlapPair R y z) u =
      overlapProd (U ∩ W) (overlapPair R y z) v :=
    prod_congr rfl fun k hk => by rw [eq k hk]
  rw [overlapWide,overlapWide,overlapRay,overlapRay,h]

omit [Fintype I] in
theorem overlap_wide_support (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (U W : Finset I) (u : I → V) (y z : V)
    (g : 0 < overlapWide p R θ P U W u y z) :
    overlapGood p R θ P U.card (U ∩ W) u y ∧ overlapGood p R θ P W.card (U ∩ W) u z := by
  have h := (strict_mul (mul_nonneg (overlap_filter_nn ..) (overlap_filter_nn ..))
    (overlap_ray_nn (f:=overlapPair R y z) (fun _ => (overlap_pair_bounds ..).1) _ _ _)).mp g
  have c := (strict_mul (overlap_filter_nn ..) (overlap_filter_nn ..)).mp h.1
  have t := overlap_ray_active _ _ h.2
  have a₁ := overlap_filter_active c.1
  have a₂ := overlap_filter_active c.2
  refine ⟨⟨a₁,?_⟩,⟨a₂,?_⟩⟩
  · intro k hk
    by_contra n
    have a := t k hk
    simp [overlapPair,brushMark,n] at a
  intro k hk
  by_contra n
  have a := t k hk
  simp [overlapPair,brushMark,n] at a

theorem overlap_select_full (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) (e : Paths.density p R = P) :
    (p 0).av (overlapSelect p R θ P a) = 1 :=
  overlap_filter_full ((mul_pos w (pow_pos hp _)).trans_le (overlap_rich n w l hp e))

end FormalResearch.Discrete.Paths.Fan
