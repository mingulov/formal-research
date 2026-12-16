import FormalResearch.Discrete.FanPhaseRestore

/-!
# Equality on two letters forces a two-event cover
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def dichotomyMatch (z : Fin 2 → Bool) := z 1 = z 0

def dichotomyScore (a b : ℕ) (P : ℝ) := (b:ℝ)*(1-2*P)*P^(a-1)

theorem dichotomy_cover {k' : I} {q : Fin 2 → Law Bool}
    (hi : i ∈ parents A j) (hw : i ∈ parents A k') (hp : 0 < P)
    (e : Paths.density q dichotomyMatch = P) (u : Atomic A q dichotomyMatch C) :
    1 ≤ C * ((q 0).p true / P^(parents A j).card +
      ((q 1).p false/P)^(parents A k').card) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block q) dichotomyMatch
  obtain ⟨ν,f,g⟩ := u
  have v : overlapPins A q ν P C := by rw [← e]; exact g
  have a := overlap_right v hp j true
  have b := overlap_left v hp pl (parents A k') (fun x => x = false)
  rw [Law.mass_single] at b
  rw [mul_add]
  refine le_trans ?_ (add_le_add a b)
  rw [Law.mass,Law.mass,← Law.av_add]
  conv_lhs => rw [← ν.av_const 1]
  apply av_support_le
  intro z hz
  have t := f z hz
  rw [← scan_parents] at t
  by_cases w : z 0 j = true
  · rw [if_pos w]; split <;> norm_num
  have y : z 1 i = z 0 j := t i j hi
  have d : z 1 i = z 0 k' := t i k' hw
  have r : z 0 k' = false := Bool.eq_false_iff.mpr (by rw [← d,y]; exact w)
  have h : overlapAll (parents A k') (fun x => x = false) z := by
    intro l hl
    exact (show z 1 l = z 0 k' from t l k' hl).trans r
  rw [if_neg w,if_pos h]; norm_num

theorem dichotomy_test {k' : I} (hi : i ∈ parents A j) (hw : i ∈ parents A k')
    (hp : 0 < P) (g : FiniteAt A 2 P C) (n : 0 ≤ β) (b : β ≤ 1)
    (v : 0 ≤ L) (u : L ≤ 1) (p : β+(1-2*β)*L = P) :
    1 ≤ C*(β/P^(parents A j).card + (L/P)^(parents A k').card) := by
  let q := sides (coin (1-L) (sub_nonneg.mpr u) (by linarith)) (coin β n b)
  have e : Paths.density q dichotomyMatch = P := by
    rw [← (brush_means q dichotomyMatch).2]
    norm_num [q,Law.av,brushCol,brushMark,dichotomyMatch,sides,coin]
    linarith only [p]
  have t := dichotomy_cover hi hw hp e (g (by simp) q dichotomyMatch e)
  simpa [q,coin,sides] using t

end FormalResearch.Discrete.Paths.Fan
