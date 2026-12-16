import FormalResearch.Discrete.FanPermitCondition

/-!
# A thinned off-diagonal relation with an exact neighborhood floor
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]
abbrev PermitV (m : ℕ) := Option (Fin m)

def permitPriors (m : ℕ) [NeZero m] (q : Law Bool) : Fin 2 → Law (PermitV m) :=
  let u := uniform (Fin m)
  sides (u.map some) ((q.independent u).map (fun z => if z.1 then some z.2 else none))

def permitDifferent (z : Fin 2 → PermitV m) := z 0 ≠ none ∧ z 1 ≠ z 0

theorem permit_late (q : Law Bool) (G : PermitV m → Prop) (h : ¬G none) :
    (permitPriors m q 0).mass G =
      q.p true * (uniform (Fin m)).mass (fun x => G (some x)) := by
  change ((q.independent (uniform (Fin m))).map
    (fun z => if z.1 then some z.2 else none)).mass G = _
  rw [Law.mass_map,Law.independent_mass]
  conv_lhs => unfold Law.av
  simp [h,Law.mass,Law.av_const]

theorem permit_density (m : ℕ) [NeZero m] (q : Law Bool) :
    Paths.density (permitPriors m q) permitDifferent = q.p true * (1 - 1/(m:ℝ)) := by
  rw [← row_mean]
  change ((uniform (Fin m)).map some).av _ = _
  rw [Law.av_map]
  refine Eq.trans ?_ ((uniform (Fin m)).av_const _)
  apply Law.av_congr
  intro x _
  rw [permit_late q _ (by simp [hit,permitDifferent,sides])]
  have e : (fun y : Fin m => hit permitDifferent (some y) (some x)) = (fun y => ¬ y = x) := by
    funext y
    simp [hit,permitDifferent,sides,eq_comm]
  rw [e,mass_compl,Law.mass_single]
  simp [uniform,one_div]

omit [Fintype I] [DecidableEq I] in
theorem permit_floor (q : Law Bool) (U : Finset I) (x : I → PermitV m) :
    q.p true * (1-(U.card:ℝ)/m) ≤ volume (permitPriors m q) permitDifferent U x := by
  let f (i : I) := (x i).getD 0
  let B := U.image f
  let G (y : PermitV m) := y ≠ none ∧ y.getD 0 ∉ B
  have t : (permitPriors m q 0).mass G = q.p true * (1-(B.card:ℝ)/m) := by
    rw [permit_late q _ (by simp [G])]
    have e : (fun y => G (some y)) = (fun y => ¬y ∈ B) := by funext y; simp [G]
    rw [e,mass_compl,finite_uniform]
  have sub : (permitPriors m q 0).mass G ≤ volume (permitPriors m q) permitDifferent U x := by
    apply Law.mass_le
    intro y h i hi
    exact ⟨h.1,fun e => h.2 (mem_image.mpr ⟨i,hi,congrArg (fun z => z.getD 0) e⟩)⟩
  rw [t] at sub
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (by exact_mod_cast (show B.card ≤ U.card from card_image_le))
      (Nat.cast_nonneg _)) _) (q.nn _)) sub

end FormalResearch.Discrete.Paths.Fan
