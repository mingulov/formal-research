import FormalResearch.Discrete.FanMandatoryCap

/-!
# Building the high type on arbitrary overlaps

Remove mass c−P from the high-only region and normalize the
remainder. The removed part supplies the mandatory redraw.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


theorem difference_mass (β : Law V) (H F : V → Prop) :
    β.mass H - β.mass F ≤ β.mass (fun i => H i ∧ ¬F i) := by
  rw [Law.mass,Law.mass,← Law.av_sub,Law.mass]
  apply Law.av_le
  intro i
  by_cases a : H i <;> by_cases b : F i <;> simp [a,b]

theorem high_letters (hp : 0 < P) (c : P < β.mass H) (b : β.mass F < P)
    (n : 0 ≤ a) (limit : a * β.mass F ≤ β.mass H-P) :
    ∃ γ ν : Law V,
      (∀ i, 0 < γ.p i → H i) ∧ (∀ i, 0 < ν.p i → H i ∧ ¬F i) ∧
      (∀ i, P*γ.p i ≤ β.p i) ∧ (∀ i, P*(γ.p i+a*(ν.p i-γ.p i)) ≤ β.p i) := by
  let G (i : V) := H i ∧ ¬F i
  let ν := restrictLaw β G
  let r (i : V) := β.p i * (if H i then 1 else 0)
  let t (i : V) := r i-(β.mass H-P)*ν.p i
  have sm : β.mass H-β.mass F ≤ β.mass G := difference_mass _ _ _
  have g : 0 < β.mass G := by linarith
  have p := sub_pos.mpr c
  have vp (i : V) (z : 0 < ν.p i) : H i ∧ ¬F i := ((restrict_pos g i).mp z).2
  have rn (i) : 0 ≤ r i := mul_nonneg (β.nn i) (by split <;> norm_num)
  have rl (i) : r i ≤ β.p i := by unfold r; split <;> simp [β.nn]
  have low (i) : 0 ≤ t i := by
    rcases (ν.nn i).eq_or_lt with z|z
    · simp [t,← z,rn]
    have e : r i = β.p i := by unfold r; rw [if_pos (vp i z).1,mul_one]
    unfold t
    rw [e,sub_nonneg,mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith : β.mass H-P ≤ β.mass G) z.le).trans
      (restrict_bound g i)
  have eq : ∑ i, t i = P := by
    unfold t
    rw [sum_sub_distrib,← mul_sum,Law.total,show ∑ i, r i = β.mass H from rfl]
    ring
  let γ : Law V := ⟨fun i => t i/P,fun i => div_nonneg (low i) hp.le,
    by rw [← sum_div,eq,div_self hp.ne']⟩
  have key (i) : P*γ.p i = t i := mul_div_cancel₀ _ hp.ne'
  have cost (i) : t i ≤ r i := sub_le_self _ (mul_nonneg p.le (ν.nn _))
  refine ⟨γ,ν,?_,vp,?_,?_⟩
  · intro i h
    have e := (mul_pos hp h).trans_le ((key i).le.trans (cost i))
    by_contra v
    simp [r,v] at e
  · exact fun i => (key i).le.trans ((cost i).trans (rl i))
  intro i
  have f : a*(β.mass H * ν.p i - r i) ≤ (β.mass H-P)*ν.p i := by
    rcases (ν.nn i).eq_or_lt with z|z
    · rw [← z,mul_zero,zero_sub,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos n (neg_nonpos.mpr (rn i))
    have y : r i = β.p i := by unfold r; rw [if_pos (vp i z).1,mul_one]
    have e : β.mass H*ν.p i-r i ≤ β.mass F*ν.p i := by
      rw [y]
      linarith only [mul_le_mul_of_nonneg_right sm z.le,restrict_bound g i]
    exact (mul_le_mul_of_nonneg_left e n).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right limit z.le)
  have e : P*γ.p i = r i-(β.mass H-P)*ν.p i := key i
  linarith only [e,f,rl i,congrArg (fun y : ℝ => a*y) e]

end FormalResearch.Discrete.Paths.Fan
