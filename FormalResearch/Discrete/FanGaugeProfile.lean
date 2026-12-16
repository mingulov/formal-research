import FormalResearch.Discrete.FanGaugeTernary

/-!
# A closed positive profile at every width and copy count
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

/-- Use the actual long width b. The maximum keeps the expression
positive even when the long row is below the exponential scale. -/
def gaugeLoad (a b : ℕ) := max 1 ((b:ℝ)*(1/2)^a)
def gaugeIndex (T : ℝ) := T/(1+log T)
def gaugeFactor (a b d : ℕ) : ℝ :=
  (gaugeIndex (gaugeLoad a b))^((d:ℝ)/(d+1))

theorem gauge_index (x : 1 ≤ t) :
    1 ≤ gaugeIndex t ∧ gaugeIndex t ≤ t ∧
      1+log t ≤ 2*(1+log (gaugeIndex t)) := by
  have p := zero_lt_one.trans_le x
  have l := log_nonneg x
  have z : 0 < 1+log t := by positivity
  refine ⟨(one_le_div z).mpr (by linarith only [log_le_sub_one_of_pos p]),
    div_le_self p.le (by linarith only [l]),?_⟩
  rw [gaugeIndex,log_div p.ne' z.ne']
  have g := log_le_sub_one_of_pos (show 0 < (1+log t)/2 by positivity)
  rw [log_div z.ne' (by norm_num)] at g
  linarith only [g,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem gauge_split (q : 1 ≤ d) (b : 1 ≤ x) :
    ∃ s : ℝ, 1 ≤ s ∧ x^((d:ℝ)/(d+1))=s^d ∧ s^d*s=x ∧ log x ≤ 2*log (s^d) := by
  have p := zero_lt_one.trans_le b
  let y := 1/((d:ℝ)+1)
  let s := x^y
  have l : 1 ≤ s := one_le_rpow b (by unfold y;positivity)
  have k : 1 ≤ s^d := one_le_pow₀ l
  have h : s^d*s=x := by
    rw [← pow_succ]
    unfold s y
    rw [← rpow_mul_natCast p.le]
    push_cast
    rw [one_div,inv_mul_cancel₀ (by positivity),rpow_one]
  refine ⟨s,l,?_,h,?_⟩
  · unfold s y
    rw [← rpow_mul_natCast p.le]
    congr 1
    ring
  have t : s ≤ s^d := by simpa using pow_le_pow_right₀ l q
  conv_lhs => rw [← h,log_mul (zero_lt_one.trans_le k).ne' (zero_lt_one.trans_le l).ne']
  linarith only [log_le_log (zero_lt_one.trans_le l) t]

theorem gauge_enough (a b : ℕ) (q : 1 ≤ d) :
    ∃ s : ℝ, 1 ≤ s ∧ gaugeFactor a b d=s^d ∧
      (b:ℝ)*(1/2)^a ≤ 4*gaugeFactor a b d*s*(1+log (gaugeFactor a b d)) := by
  let t := gaugeLoad a b
  have n : 1 ≤ t := le_max_left _ _
  have x : (b:ℝ)*(1/2)^a ≤ t := le_max_right _ _
  obtain ⟨p,_,h⟩ := gauge_index n
  obtain ⟨s,l,r,w,v⟩ := gauge_split q p
  refine ⟨s,l,r,?_⟩
  unfold gaugeFactor
  change _ ≤ 4*(gaugeIndex t)^((d:ℝ)/(d+1))*s*(1+log ((gaugeIndex t)^((d:ℝ)/(d+1))))
  rw [r,mul_assoc 4,w]
  have g : gaugeIndex t*(1+log t)=t := by
    exact div_mul_cancel₀ _ (by have := log_nonneg n;positivity)
  have m : 1+log t ≤ 4*(1+log (s^d)) := by linarith only [h,v]
  linarith only [g,x,mul_le_mul_of_nonneg_left m (zero_le_one.trans p)]

end FormalResearch.Discrete.Paths.Fan
