import FormalResearch.Discrete.TightEntropy

/-!
# Conditionally independent copies

Duplicate a sample conditional on a prescribed key. Both marginals are
the original law, and the entropy cost of the duplication is exactly
the entropy of the key, even with empty fibers.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def Law.clonedWeight (p : Law α) (key : α → β) (x y : α) : ℝ :=
  if key x = key y then p.p x * p.p y / (p.map key).p (key x) else 0

theorem Law.cloned_symm (p : Law α) (key : α → β) (x y : α) :
    p.clonedWeight key x y = p.clonedWeight key y x := by
  by_cases e : key x = key y
  · simp [clonedWeight,e,mul_comm]
  · simp [clonedWeight,e,Ne.symm e]

theorem Law.cloned_row (p : Law α) (key : α → β) (x : α) :
    ∑ y, p.clonedWeight key x y = p.p x := by
  rcases (p.nn x).eq_or_lt with h|h
  · simp [clonedWeight,← h]
  have e : ∑ y, p.clonedWeight key x y =
      p.p x * (p.map key).p (key x) / (p.map key).p (key x) := by
    conv_rhs => lhs; rhs; change ∑ y, if key y = key x then p.p y else 0
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro y _
    by_cases v : key x = key y
    · simp [clonedWeight,v]
    · simp [clonedWeight,v,Ne.symm v]
  rw [e,mul_div_cancel_right₀ _ (p.map_pos key x h).ne']

def Law.clone (p : Law α) (key : α → β) : Law (α × α) where
  p z := p.clonedWeight key z.1 z.2
  nn z := by
    unfold clonedWeight
    split
    · exact div_nonneg (mul_nonneg (p.nn _) (p.nn _)) ((p.map key).nn _)
    · exact le_rfl
  total := by rw [Fintype.sum_prod_type]; simp only [p.cloned_row,p.total]

theorem Law.clone_support (p : Law α) (key : α → β) (x y : α)
    (h : 0 < (p.clone key).p (x,y)) : key x = key y ∧ 0 < p.p x ∧ 0 < p.p y := by
  change 0 < p.clonedWeight key x y at h
  by_cases e : key x = key y
  · refine ⟨e,?_,?_⟩
    · exact (p.nn _).lt_of_ne (by intro hx; simp [clonedWeight,← hx] at h)
    · exact (p.nn _).lt_of_ne (by intro hy; simp [clonedWeight,← hy] at h)
  simp [clonedWeight,e] at h

theorem Law.clone_first (p : Law α) (key : α → β) (f : α → ℝ) :
    (p.clone key).av (fun z => f z.1) = p.av f := by
  rw [av,Fintype.sum_prod_type]
  simp only [clone,← sum_mul,cloned_row]
  rfl

theorem Law.clone_second (p : Law α) (key : α → β) (f : α → ℝ) :
    (p.clone key).av (fun z => f z.2) = p.av f := by
  rw [av,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  change (∑ x, p.clonedWeight key x y * f y) = p.p y * f y
  rw [← sum_mul]
  simp_rw [cloned_symm p key _ y,cloned_row]

theorem Law.H_clone (p : Law α) (key : α → β) :
    (p.clone key).H = 2*p.H - (p.map key).H := by
  have e : (p.clone key).av (fun z => log ((p.clone key).p z)) =
      (p.clone key).av (fun z =>
        log (p.p z.1) + log (p.p z.2) - log ((p.map key).p (key z.1))) := by
    apply av_congr
    rintro ⟨x,y⟩ h
    obtain ⟨v,hx,hy⟩ := p.clone_support key x y h
    simp only [clone,clonedWeight,if_pos v,
      Real.log_div (mul_pos hx hy).ne' (p.map_pos key x hx).ne',Real.log_mul hx.ne' hy.ne']
  rw [H,e,av_sub,av_add,p.clone_first key (fun x => log (p.p x)),
    p.clone_second key (fun x => log (p.p x)),
    p.clone_first key (fun x => log ((p.map key).p (key x))),H,H,av_map]
  ring

end FormalResearch.Discrete.Tight
