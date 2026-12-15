import FormalResearch.Discrete.FanRampRepair

/-!
# The original low contribution survives one more leaf

The row after extension is not a fresh sample. Each row keeps
exactly its original mass times its retention factor.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {A : ℝ}

def lowKeep (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (i : I)
    (ν : Law (Assignment 2 I V)) :=
  ∑ v, if rowMass p R v < P then centerProb ν i v * tagRatio p R P v else 0

theorem low_keep_bounds (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (hp : 0 < P)
    (i : I) (ν : Law (Assignment 2 I V)) :
    0 ≤ lowKeep p R P i ν ∧ lowKeep p R P i ν ≤ ν.av (stepKeep p R P i) := by
  let μ := ν.map (fun z => z 1 i)
  have f : ν.av (stepKeep p R P i) = μ.av (tagRatio p R P) := by
    unfold μ; rw [Law.av_map]; rfl
  have z (v : V) : 0 ≤ μ.p v * tagRatio p R P v :=
    mul_nonneg (μ.nn _) (le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le))
  rw [f,Law.av,lowKeep]
  constructor
  · apply sum_nonneg
    intro v _
    rw [center_prob_eq]
    split
    · exact z v
    exact le_rfl
  apply sum_le_sum
  intro v _
  rw [center_prob_eq]
  split
  · exact le_rfl
  exact z v

theorem center_step (hp : 0 < P) (u : 0 < ν.av (stepKeep p R P i)) (j : I) (v : V) :
    ν.av (stepKeep p R P i) * centerProb (stepLaw p R hp i j ν) i v =
      centerProb ν i v * tagRatio p R P v := by
  let T := sides ({i}:Finset I) ∅
  let a := (fun (_ : Fin 2) (_ : I) => v)
  have e : pin T a = fun z => z 1 i = v := by
    funext z
    have ez : z = sides (z 1) (z 0) := by funext a; fin_cases a <;> rfl
    rw [ez,pin_pair]
    simp [T,a,onSet,sides]
  have z := step_mass hp u T a j
  rw [e] at z
  refine z.trans ?_
  unfold centerProb
  rw [mul_comm,Law.mass,← Law.av_scale]
  apply ν.av_congr
  intro x _
  change stepKeep p R P i x * (stepKernel p R i x).mass (fun _ => x 1 i = v) = _
  by_cases b : x 1 i = v
  · simp [Law.mass,b,Law.av_const,stepKeep,tagRatio]
  simp [Law.mass,b,Law.av_const]

theorem retained_low (hp : 0 < P) (u : 0 < ν.av (stepKeep p R P i)) (j : I) :
    ν.av (stepKeep p R P i) * lowShare p R P i (stepLaw p R hp i j ν) =
      lowKeep p R P i ν := by
  simp only [lowShare,lowKeep,mul_sum,mul_ite,mul_zero,center_step hp u]

theorem restore_step (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (pl : P < 1) (h : 0 < W) (e : Paths.density p R = P)
    (u : ∀ z, 0 < ν.p z → fits (crop D J) R z) (t : AcceptsBudget (crop D J) p P W ν)
    (z : 0 < A) (l : A ≤ 1) (f : P*A = surviving p R P)
    (lower : A ≤ instanceRetention D p R) :
    A+(1-A)*W*lowKeep p R P i ν ≤ instanceRetention D p R := by
  obtain ⟨b₁,b₂⟩ := low_keep_bounds p R hp i ν
  rcases le_or_gt (ν.av (stepKeep p R P i)) 0 with v|v
  · rwa [le_antisymm (b₂.trans v) b₁,mul_zero,add_zero]
  have a := restore_prepaid r hp (mul_pos h v) (step_valid r g hj hp u v)
    (extension_cap r g hj hp h v t) z.le l f
  rw [mul_assoc (1-A) (W * _),mul_assoc W,retained_low hp v,← mul_assoc] at a
  have w := add_pos_of_pos_of_nonneg z (mul_nonneg (mul_nonneg (sub_nonneg.mpr l) h.le) b₁)
  exact inverse_feasible w (star_prepaid r hp pl w e a)

end FormalResearch.Discrete.Paths.Fan
