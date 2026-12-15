import FormalResearch.Discrete.TightEntropy

/-!
# Entropy cost of a finite fiber sum

Averaging a law within each fiber increases its entropy by exactly
the log-size gain minus its conditional entropy. The three inequalities
at the end implement respectively a stationary fill, a genuine update,
and a reversed update. They are inequalities for test functions, so no
path disintegration or positive-eigenvalue hypothesis is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def cell (k : α → β) (f : α → ℝ) (x : α) := ∑ y, if k y = k x then f y else 0

def degree (k : α → β) := cell k (fun _ => 1)

omit [Fintype β] in
theorem cell_eq (k : α → β) (f : α → ℝ) {x y : α} (e : k x = k y) :
    cell k f x = cell k f y := by unfold cell; rw [e]

omit [Fintype β] in
theorem degree_eq (k : α → β) {x y : α} (e : k x = k y) :
    degree k x = degree k y := cell_eq k _ e

omit [Fintype β] in
theorem le_cell (k : α → β) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (x : α) : f x ≤ cell k f x := by
  have v := single_le_sum (f:=fun y => if k y = k x then f y else 0)
    (fun y _ => by split <;> simp [hf]) (mem_univ x)
  simpa only [cell,if_true] using v

omit [Fintype β] in
theorem degree_pos (k : α → β) (x : α) : 0 < degree k x :=
  zero_lt_one.trans_le (le_cell k _ (fun _ => zero_le_one) x)

omit [Fintype β] in
theorem Law.Supports.cell (p : Law α) {f : α → ℝ} (hf : p.Supports f) (k : α → β) :
    p.Supports (cell k f) :=
  ⟨fun x => (hf.1 x).trans (le_cell k f hf.1 x),
    fun x hx => (hf.2 x hx).trans_le (le_cell k f hf.1 x)⟩

/-- Fiberwise normalized weights sum to one even if some fibers carry
no mass. The division convention outside the support is irrelevant. -/
theorem Law.reweight_total (p : Law α) (k : α → β) {f : α → ℝ} (hf : p.Supports f) :
    (∑ x, (p.map k).p (k x) * f x / cell k f x) = 1 := by
  simp only [map,sum_mul,sum_div]
  rw [sum_comm,← p.total]
  apply sum_congr rfl
  intro y _
  rcases (p.nn y).eq_or_lt with h|h
  · simp [← h]
  have v : (∑ x, (if k y = k x then p.p y else 0) * f x / cell k f x) =
      p.p y * cell k f y / cell k f y := by
    conv_rhs => lhs; rhs; unfold cell
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro x _
    by_cases e : k x = k y
    · rw [if_pos e.symm,if_pos e,cell_eq k f e]
    · simp [e,Ne.symm e]
  rw [v,mul_div_cancel_right₀ _ ((hf.cell p k).2 y h).ne']

theorem Law.cell_bound (p : Law α) (k : α → β) {f : α → ℝ} (hf : p.Supports f) :
    p.av (fun x => log (f x)) + p.H - (p.map k).H ≤
      p.av (fun x => log (cell k f x)) := by
  let w (x) := (p.map k).p (k x) * f x / cell k f x
  have hw : p.Supports w :=
    ⟨fun x => div_nonneg (mul_nonneg ((p.map k).nn _) (hf.1 x)) ((hf.cell p k).1 x),
      fun x hx => div_pos (mul_pos (p.map_pos k x hx) (hf.2 x hx)) ((hf.cell p k).2 x hx)⟩
  have a := p.linear_log w hw
  have e : p.av (fun x => log (w x)) = p.av
      (fun x => log ((p.map k).p (k x)) + log (f x) - log (cell k f x)) := by
    apply p.av_congr
    intro x hx
    have d := p.map_pos k x hx
    unfold w
    rw [Real.log_div (mul_pos d (hf.2 x hx)).ne'
      ((hf.cell p k).2 x hx).ne',Real.log_mul d.ne' (hf.2 x hx).ne']
  have total : ∑ x, w x = 1 := p.reweight_total k hf
  rw [e,av_sub,av_add,total] at a
  rw [show (p.map k).H = -(p.map k).av (fun y => log ((p.map k).p y)) by rfl,av_map]
  linarith

def Law.mean (p : Law α) (k : α → β) : Law α where
  p x := (p.map k).p (k x) / degree k x
  nn x := div_nonneg ((p.map k).nn _) (degree_pos k x).le
  total := by
    have v := p.reweight_total k (f:=fun _ => 1) ⟨fun _ => zero_le_one,fun _ _ => zero_lt_one⟩
    simpa only [degree,mul_one] using v

theorem Law.mean_av (p : Law α) (k : α → β) (f : α → ℝ) :
    (p.mean k).av f = p.av (fun x => cell k f x / degree k x) := by
  simp only [av,mean,map,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [cell,sum_div,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases e : k y = k x
  · rw [if_pos e.symm,if_pos e,degree_eq k e]
    ring
  · simp [e,Ne.symm e]

theorem Law.mean_fixed (p : Law α) (k : α → β) (f : α → ℝ)
    (e : ∀ x y, k x = k y → f x = f y) :
    (p.mean k).av f = p.av f := by
  rw [mean_av]
  apply av_congr
  intro x _
  apply (div_eq_iff (degree_pos k x).ne').mpr
  rw [degree,cell,cell,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : k y = k x
  · simp [h,e y x h]
  · simp [h]

theorem Law.mean_map (p : Law α) (k : α → β) : ((p.mean k).map k).p = (p.map k).p := by
  funext b
  let f (x) : ℝ := if k x = b then 1 else 0
  have v := p.mean_fixed k f (fun x y e => by simp [f,e])
  simp only [av,f,mul_ite,mul_one,mul_zero] at v
  exact v

theorem Law.mean_H (p : Law α) (k : α → β) :
    (p.mean k).H = (p.map k).H + p.av (fun x => log (degree k x)) := by
  have e : (p.mean k).av (fun x => log ((p.mean k).p x)) =
      p.av (fun x => log ((p.map k).p (k x)) - log (degree k x)) := by
    rw [mean_fixed p k _ (by
      intro x y h
      change log ((p.map k).p (k x) / degree k x) =
        log ((p.map k).p (k y) / degree k y)
      rw [degree_eq k h,h])]
    exact p.av_congr fun x hx => Real.log_div (p.map_pos k x hx).ne' (degree_pos k x).ne'
  rw [H,e,av_sub,H,av_map]
  ring

def Law.drop (p : Law α) (k : α → β) := (p.mean k).H - p.H

theorem Law.drop_nonneg (p : Law α) (k : α → β) : 0 ≤ p.drop k := by
  have e := p.cell_bound k (f:=fun _ => 1) ⟨fun _ => zero_le_one,fun _ _ => zero_lt_one⟩
  rw [av_const,Real.log_one,zero_add] at e
  rw [drop,p.mean_H]
  unfold degree
  linarith

theorem Law.mean_support (p : Law α) (k : α → β) {f : α → ℝ} (hf : p.Supports f) :
    (p.mean k).Supports (cell k f) := by
  refine ⟨(hf.cell p k).1,fun x hx => ?_⟩
  have h : 0 < (p.map k).p (k x) := by
    rcases ((p.map k).nn (k x)).eq_or_lt with v|v
    · change 0 < (p.map k).p (k x) / degree k x at hx
      simp [← v] at hx
    exact v
  obtain ⟨y,hy,ky⟩ := p.preimage_pos k _ h
  rw [← cell_eq k f ky]
  exact (hf.cell p k).2 y hy

theorem Law.fill (p : Law α) (k : α → β) {f : α → ℝ} (hf : p.Supports f) :
    p.av (fun x => log (f x)) + p.av (fun x => log (degree k x)) - p.drop k ≤
      p.av (fun x => log (cell k f x)) := by
  rw [drop,p.mean_H]
  linarith only [p.cell_bound k hf]

theorem Law.backward (p : Law α) (k : α → β) {f : α → ℝ} (hf : p.Supports f) :
    p.av (fun x => log (f x)) + p.av (fun x => log (degree k x)) - p.drop k ≤
      (p.mean k).av (fun x => log (cell k f x)) := by
  rw [p.mean_fixed k _ (fun _ _ h => congrArg log (cell_eq k f h))]
  exact p.fill k hf

theorem Law.forward (p : Law α) (k : α → β) {f : α → ℝ} (hf : (p.mean k).Supports f) :
    (p.mean k).av (fun x => log (f x)) + p.av (fun x => log (degree k x)) ≤
      p.av (fun x => log (cell k f x)) := by
  have e := (p.mean k).cell_bound k hf
  have d : ((p.mean k).map k).H = (p.map k).H := by
    unfold H av
    rw [p.mean_map k]
  rw [d,p.mean_H,p.mean_fixed k _ (fun _ _ h => congrArg log (cell_eq k f h))] at e
  linarith

end FormalResearch.Discrete.Tight
