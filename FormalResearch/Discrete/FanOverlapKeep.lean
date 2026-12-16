import FormalResearch.Discrete.FanOverlapChance

/-!
# Truncating the shared law while retaining half the moment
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

def overlapKeep (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (θ P α : ℝ)
    (a b : ℕ) (S : Finset I) (u : I → V) :=
  if α*P^a ≤ overlapChance p R θ P b S u then overlapChance p R θ P b S u else 0

def overlapMass (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) :=
  (iid I (p 1)).av (overlapKeep p R θ P α a b S)

omit [Fintype I] [DecidableEq I] in
theorem overlap_keep_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u : I → V) :
    0 ≤ overlapKeep p R θ P α a b S u ∧
    overlapKeep p R θ P α a b S u ≤ overlapChance p R θ P b S u := by
  unfold overlapKeep overlapChance
  split <;> simp [Law.mass_nonneg]

theorem overlap_mass_half (hp : 0 < P) (u : 0 < α)
    (h : 2*α*P^a ≤ overlapMoment p R θ P b S.card) :
    0 < overlapMass p R θ P α a b S ∧
    overlapMoment p R θ P b S.card ≤ 2 * overlapMass p R θ P α a b S := by
  have g := (iid I (p 1)).av_le (f:=overlapChance p R θ P b S)
    (g:=fun v => overlapKeep p R θ P α a b S v + α*P^a) (by
      intro v
      unfold overlapKeep
      split
      · exact le_add_of_nonneg_right (by positivity)
      rename_i q
      simpa using (lt_of_not_ge q).le)
  rw [overlap_chance_full,Law.av_add,Law.av_const] at g
  unfold overlapMass
  constructor <;> linarith only [h,g,show 0 < α*P^a by positivity]

def overlapStart (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u : I → V) :=
  (overlapMass p R θ P α a b S)⁻¹ * overlapKeep p R θ P α a b S u

theorem overlap_start_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u : I → V) :
    0 ≤ overlapStart p R θ P α a b S u :=
  mul_nonneg (inv_nonneg.mpr (av_nn _ (fun _ => (overlap_keep_nn ..).1)))
    (overlap_keep_nn ..).1

theorem overlap_start_bound {v : I → V} (h : 0 < overlapStart p R θ P α a b S v) :
    α * P^a ≤ overlapChance p R θ P b S v := by
  by_contra g
  simp [overlapStart,overlapKeep,g] at h

theorem overlap_start_full (hp : 0 < P) (u : 0 < α)
    (h : 2*α*P^a ≤ overlapMoment p R θ P b S.card) :
    (iid I (p 1)).av (overlapStart p R θ P α a b S) = 1 := by
  unfold overlapStart
  rw [Law.av_scale]
  exact inv_mul_cancel₀ (overlap_mass_half hp u h).1.ne'

theorem overlap_start_pay (n : 1 ≤ b) (s : S.card ≤ b) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) (u : 0 < α) (h : 2*α*P^a ≤ overlapMoment p R θ P b S.card)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^(S ∩ T 1).card * (block (brushPinned p T z 1)).av (overlapStart p R θ P α a b S) ≤ 4 := by
  obtain ⟨v,c⟩ := overlap_mass_half hp u h
  unfold overlapStart
  rw [Law.av_scale,mul_left_comm,inv_mul_le_iff₀ v]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Law.av_le _ (fun y => (overlap_keep_nn p R θ P α a b S y).2)) (by positivity)) ?_
  linarith only [overlap_chance_pay n s w l hp p R T z,c]

end FormalResearch.Discrete.Paths.Fan
