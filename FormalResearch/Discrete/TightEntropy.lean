import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite probability and entropy inequalities for tight cycles

Zero weights are admissible, but all applications of the log identity
check positivity on the support. No entropy convention is assumed for
subnormalized laws.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

structure Law (α : Type) [Fintype α] where
  p : α → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def Law.av (p : Law α) (f : α → ℝ) := ∑ x, p.p x * f x

def Law.H (p : Law α) := -p.av (fun x => log (p.p x))

def Law.Supports (p : Law α) (f : α → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x, 0 < p.p x → 0 < f x

def Law.map (p : Law α) (g : α → β) : Law β where
  p y := ∑ x, if g x = y then p.p x else 0
  nn y := sum_nonneg fun x _ => by split <;> simp [p.nn]
  total := by rw [sum_comm]; simp [p.total]

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  p _ := (Fintype.card α : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [nsmul_eq_mul,Fintype.card_ne_zero]

theorem Law.exists_pos (p : Law α) : ∃ x, 0 < p.p x := by
  by_contra! h
  have v := sum_nonpos (s:=univ) (fun x _ => h x)
  rw [p.total] at v
  exact one_pos.not_ge v

theorem Law.av_const (p : Law α) (c : ℝ) : p.av (fun _ => c) = c := by
  rw [av,← sum_mul,p.total,one_mul]

theorem Law.av_add (p : Law α) (f g : α → ℝ) :
    p.av (fun x => f x + g x) = p.av f + p.av g := by
  simp only [av,mul_add,sum_add_distrib]

theorem Law.av_sub (p : Law α) (f g : α → ℝ) :
    p.av (fun x => f x - g x) = p.av f - p.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem Law.av_congr (p : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < p.p x → f x = g x) : p.av f = p.av g := by
  apply sum_congr rfl
  intro x _
  rcases (p.nn x).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  rw [h x e]

theorem Law.av_map (p : Law α) (g : α → β) (f : β → ℝ) :
    (p.map g).av f = p.av (fun x => f (g x)) := by
  simp only [av,map,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem Law.map_pos (p : Law α) (g : α → β) (x : α) (hx : 0 < p.p x) :
    0 < (p.map g).p (g x) := by
  have e : p.p x = if g x = g x then p.p x else 0 := by simp
  exact hx.trans_le (e.le.trans (single_le_sum (f:=fun a => if g a = g x then p.p a else 0)
    (fun a _ => by split <;> simp [p.nn]) (mem_univ x)))

theorem Law.preimage_pos (p : Law α) (g : α → β) (y : β) (hy : 0 < (p.map g).p y) :
    ∃ x, 0 < p.p x ∧ g x = y := by
  by_contra! h
  apply hy.not_ge
  apply sum_nonpos
  intro x _
  split
  · next e => exact le_of_not_gt fun hx => h x hx e
  · exact le_rfl

theorem Law.H_map_injective (p : Law α) (g : α → β)
    (inj : ∀ x y, 0 < p.p x → 0 < p.p y → g x = g y → x = y) :
    (p.map g).H = p.H := by
  rw [H,av_map,H]
  congr 1
  apply p.av_congr
  intro x hx
  congr 1
  change (∑ a, if g a = g x then p.p a else 0) = p.p x
  rw [sum_eq_single x]
  · simp
  · intro y _ h
    split
    · next e =>
        exact (p.nn y).eq_or_lt.elim Eq.symm fun hy => False.elim (h (inj y x hy hx e))
    · rfl
  · simp

theorem Law.H_uniform [Nonempty α] : (uniform α).H = log (Fintype.card α) := by
  change -(uniform α).av (fun _ => log (Fintype.card α : ℝ)⁻¹) = _
  rw [av_const,Real.log_inv,neg_neg]

/-- Basic variational inequality, directly from log t ≤ t−1.
The right-hand side uses all atoms, including any carrying zero mass. -/
theorem Law.linear_log (p : Law α) (f : α → ℝ) (hf : p.Supports f) :
    p.H + p.av (fun x => log (f x)) ≤ (∑ x, f x) - 1 := by
  have point (x) : p.p x * (log (f x) - log (p.p x)) ≤ f x - p.p x := by
    rcases (p.nn x).eq_or_lt with h|h
    · rw [← h,zero_mul,sub_zero]
      exact hf.1 x
    have e := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hf.2 x h) h)) h.le
    rwa [Real.log_div (hf.2 x h).ne' h.ne',mul_sub (p.p x) (_ / _),mul_div_cancel₀ _ h.ne',
      mul_one] at e
  have v := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,p.total] at v
  rw [H,neg_add_eq_sub]
  rw [← av_sub]
  exact v

theorem Law.log_sum (p : Law α) (f : α → ℝ) (hf : p.Supports f) :
    0 < ∑ x, f x ∧ p.H + p.av (fun x => log (f x)) ≤ log (∑ x, f x) := by
  let s := ∑ x, f x
  obtain ⟨i,hi⟩ := p.exists_pos
  have hs : 0 < s := (hf.2 i hi).trans_le (single_le_sum (fun x _ => hf.1 x) (mem_univ i))
  refine ⟨hs,?_⟩
  have e := p.linear_log (fun x => f x / s) ⟨fun x => div_nonneg (hf.1 x) hs.le,
    fun x hx => div_pos (hf.2 x hx) hs⟩
  have v : p.av (fun x => log (f x / s)) = p.av (fun x => log (f x) - log s) :=
    p.av_congr fun x hx => Real.log_div (hf.2 x hx).ne' hs.ne'
  rw [v,av_sub,av_const,← sum_div,show (∑ x, f x)/s = 1 from div_self hs.ne'] at e
  change _ ≤ log s
  linarith

theorem Law.H_le (p : Law α) : p.H ≤ log (Fintype.card α) := by
  have v := (p.log_sum (fun _ => 1) ⟨fun _ => zero_le_one,fun _ _ => zero_lt_one⟩).2
  rw [av_const,Real.log_one,add_zero] at v
  simpa using v

end FormalResearch.Discrete.Tight
