import FormalResearch.Discrete.FanRampEnds

/-!
# Transport an optimal star law through many new leaves

A row loses exactly a prescribed factor at each new leaf. Store
the starting masses once so that the last step can repair the
high rows only once, regardless of the total gap.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {x : V → ℝ} {h : ℕ}

structure WideStart (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ)
    (d : ℕ) (x : V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ x v
  full : ∑ v, x v = starMass d p R
  prior : ∀ v, x v ≤ (p 1).p v / P
  row : ∀ v, x v ≤ tagRatio p R P v ^ d

structure WideFlow (D : Pattern 2 I E) (i : I) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (P : ℝ) (x : V → ℝ) (h : ℕ)
    (W : ℝ) (ν : Law (Assignment 2 I V)) : Prop where
  pos : 0 < W
  valid : ∀ z, 0 < ν.p z → fits D R z
  pay : AcceptsBudget D p P W ν
  tracked : ∀ v, W * centerProb ν i v = x v * tagRatio p R P v ^ h

theorem wide_nonneg (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (hp : 0 < P) (v : V) :
    0 ≤ tagRatio p R P v :=
  le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le)

theorem flow_pos (hd : 2 ≤ d) (hp : 0 < P) (s : WideStart p R P d x)
    (a : WideFlow D i p R P x h W ν) : 0 < ν.av (stepKeep p R P i) := by
  let μ := ν.map (fun z => z 1 i)
  have f : ν.av (stepKeep p R P i) = μ.av (tagRatio p R P) := by
    unfold μ; rw [Law.av_map]; rfl
  rw [f,Law.av]
  apply Finset.sum_pos' (fun v _ => mul_nonneg (μ.nn _) (wide_nonneg p R hp _))
  obtain ⟨v,u⟩ := μ.exists_pos
  refine ⟨v,mem_univ _,mul_pos u ?_⟩
  have g : 0 < W * centerProb ν i v := by rw [center_prob_eq]; exact mul_pos a.pos u
  rw [a.tracked] at g
  have e := (pos_of_mul_pos_left g (pow_nonneg (wide_nonneg p R hp _) _)).trans_le (s.row v)
  rcases (wide_nonneg p R hp v).eq_or_lt with b|b
  · rw [← b,zero_pow (by omega : d ≠ 0)] at e
    exact False.elim (lt_irrefl _ e)
  exact b

theorem flow_step (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hd : 2 ≤ d) (hp : 0 < P) (s : WideStart p R P d x)
    (a : WideFlow (crop D J) i p R P x h W ν) :
    WideFlow D i p R P x (h+1) (W * ν.av (stepKeep p R P i)) (stepLaw p R hp i j ν) := by
  have y := flow_pos hd hp s a
  refine ⟨mul_pos a.pos y,step_valid r g hj hp a.valid y,extension_cap r g hj hp a.pos y a.pay,?_⟩
  intro v
  rw [mul_assoc,center_step hp y,← mul_assoc,a.tracked,pow_succ,mul_assoc]

end FormalResearch.Discrete.Paths.Fan
