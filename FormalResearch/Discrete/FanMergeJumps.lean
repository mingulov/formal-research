import FormalResearch.Discrete.FanAtomTrial

/-!
# All high jumps can be merged

The tangent to the exponential at the conditional mean of a
positive jump proves the comparison without conditional probabilities.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def present (x : ℝ) : ℝ := if x = 0 then 0 else 1

theorem present_split (w : Law V) (f : V → ℝ) :
    w.mass (fun i => f i = 0) = 1 - w.av (fun i => present (f i)) := by
  rw [Law.mass]
  have g : w.av (fun i => 1-present (f i)) =
      1 - w.av (fun i => present (f i)) := by rw [Law.av_sub,Law.av_const]
  rw [← g]
  apply Law.av_congr
  intro i _
  by_cases a : f i = 0 <;> simp [present,a]

theorem present_pos (n : ∀ i, 0 ≤ f i) (h : 0 < L)
    (e : s*w.av f = L) : 0 < w.av (fun i => present (f i)) := by
  have t : ∃ i, 0 < w.p i ∧ 0 < f i := by
    by_contra v
    have z : w.av f = 0 := by
      refine Eq.trans ?_ (w.av_const 0)
      apply Law.av_congr
      intro i g
      exact le_antisymm (le_of_not_gt (fun b => v ⟨i,g,b⟩)) (n i)
    rw [z,mul_zero] at e
    exact h.ne e
  obtain ⟨i,a,b⟩ := t
  apply sum_pos'
  · intro j _
    exact mul_nonneg (w.nn j) (by simp only [present]; split <;> norm_num)
  · exact ⟨i,mem_univ _,mul_pos a (by simp [present,b.ne'])⟩

theorem exp_merge (w : Law V) (f : V → ℝ) (x : ℝ)
    (e : x*w.av (fun i => present (f i)) = w.av f) :
    let b := w.av (fun i => present (f i))
    1-b+b*exp (-x) ≤ w.av (fun i => exp (-f i)) := by
  intro b
  let r (i : V) := present (f i)
  have z (i : V) : 1-r i + exp (-x)*((1+x)*r i - f i) ≤ exp (-f i) := by
    by_cases p : f i = 0
    · simp [r,p,present]
    have g := mul_le_mul_of_nonneg_left (add_one_le_exp (x-f i)) (exp_pos (-x)).le
    rw [← exp_add,show -x+(x-f i) = -f i by ring] at g
    simp only [r,present,if_neg p]
    linarith only [g]
  have t := w.av_le z
  rw [Law.av_add,Law.av_sub,Law.av_const,Law.av_scale,Law.av_sub,Law.av_scale] at t
  have a : x*w.av r = w.av f := e
  change 1-w.av r+w.av r*exp (-x) ≤ _
  linarith only [t,congrArg (fun y : ℝ => exp (-x)*y) a]

theorem merge_jumps (n : ∀ i, 0 ≤ f i) (h : 0 < L)
    (e : s*w.av f = L) (g : ∀ i, 0 < w.p i → 0 < f i → L ≤ f i) :
    ∃ x : ℝ, L ≤ x ∧ oneHit s L x ≤ trialValue s L w f := by
  let b := w.av (fun i => present (f i))
  have p : 0 < b := present_pos n h e
  let x := w.av f/b
  have a : x*b = w.av f := div_mul_cancel₀ _ p.ne'
  have l : L ≤ x := by
    rw [show x = w.av f/b from rfl,le_div_iff₀ p]
    have u : w.av (fun i => L*present (f i)) ≤ w.av f := by
      apply av_support_le
      intro i hi
      by_cases k : f i = 0
      · simp [present,k]
      simp only [present,if_neg k,mul_one]
      exact g i hi (lt_of_le_of_ne (n _) (Ne.symm k))
    rwa [Law.av_scale] at u
  have q : 1-b = w.mass (fun i => f i = 0) := (present_split w f).symm
  have u := h.trans_le l
  have k : L/(s*x) = b := by
    have t : 0 < (s:ℝ) := pos_of_mul_pos_left (e.symm ▸ h) (av_nn w n)
    rw [div_eq_iff (by positivity)]
    linarith only [e,congrArg (fun y : ℝ => s*y) a]
  refine ⟨x,l,?_⟩
  rw [full_trial s h.le n g,oneHit,k,← q]
  have m : 0 ≤ 1-b := by rw [q]; exact Law.mass_nonneg _ _
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (exp_merge w f x a) s)
      (exp_pos L).le) le_rfl

end FormalResearch.Discrete.Paths.Fan
