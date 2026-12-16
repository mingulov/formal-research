import FormalResearch.Discrete.ClockLaw

/-!
# Variational entropy for finite samplers

Use log tests rather than a KL formula on each projected space.
The anchor is biased by the density of its link. Its exact entropy
cost will be returned when taking the average over the link laws.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem av_nn (p : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.av f :=
  sum_nonneg fun x _ => mul_nonneg (p.nn x) (h x)

theorem av_support_le (p : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.p x → f x ≤ g x) : p.av f ≤ p.av g := by
  apply sum_le_sum
  intro x _
  rcases (p.nn x).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem av_sum {I : Type} (p : Law X) (s : Finset I) (f : X → I → ℝ) :
    p.av (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.av (fun x => f x i) := by
  simp only [Law.av,mul_sum]
  exact sum_comm

def draw (p : Law X) (k : X → Law Y) : Law (X × Y) where
  p z := p.p z.1 * (k z.1).p z.2
  nn _ := mul_nonneg (p.nn _) ((k _).nn _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,Law.total]

theorem strict_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a*b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    exact ⟨pos_of_mul_pos_left h hb,pos_of_mul_pos_right h ha⟩
  exact fun h => mul_pos h.1 h.2

theorem draw_pos {p : Law X} {k : X → Law Y} {z : X × Y} :
    0 < (draw p k).p z ↔ 0 < p.p z.1 ∧ 0 < (k z.1).p z.2 := by
  exact strict_mul (p.nn _) ((k _).nn _)

theorem draw_av (p : Law X) (k : X → Law Y) (f : X × Y → ℝ) :
    (draw p k).av f = p.av (fun x => (k x).av (fun y => f (x,y))) := by
  simp only [Law.av,draw,Fintype.sum_prod_type,mul_sum,mul_assoc]

/-- A zero normalizer returns the original law, never used on a
positive-probability path of the construction. -/
def tilt (p : Law X) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) : Law X :=
  if h : 0 < p.av q then
    { p := fun x => p.p x * q x / p.av q
      nn := fun x => div_nonneg (mul_nonneg (p.nn x) (hq x)) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else p

variable {p : Law X} {q : X → ℝ} {hq : ∀ x, 0 ≤ q x}

theorem tilt_pos (h : 0 < p.av q) (x : X) :
    0 < (tilt p q hq).p x ↔ 0 < p.p x ∧ 0 < q x := by
  rw [tilt,dif_pos h]
  exact (div_pos_iff_of_pos_right h).trans (strict_mul (p.nn x) (hq x))

theorem variational {t p : Law X} (hp : ∀ x, 0 < t.p x → 0 < p.p x)
    {f : X → ℝ} (hf : t.Supports f) :
    0 < p.av f ∧ t.av (fun x => log (f x)) ≤ log (p.av f) +
      (t.av (fun x => log (t.p x)) - t.av (fun x => log (p.p x))) := by
  obtain ⟨a,b⟩ := t.log_sum (fun x => p.p x * f x)
    ⟨fun x => mul_nonneg (p.nn x) (hf.1 x),fun x hx => mul_pos (hp x hx) (hf.2 x hx)⟩
  have e : t.av (fun x => log (p.p x * f x)) =
      t.av (fun x => log (p.p x) + log (f x)) :=
    t.av_congr fun x hx => log_mul (hp x hx).ne' (hf.2 x hx).ne'
  rw [e,Law.av_add,Law.H] at b
  refine ⟨a,?_⟩
  change _ ≤ log (p.av f) at b
  linarith

theorem jensen {p : Law X} {f : X → ℝ} (hf : p.Supports f) :
    0 < p.av f ∧ p.av (fun x => log (f x)) ≤ log (p.av f) := by
  simpa only [sub_self,add_zero] using variational (p := p) (fun _ hx => hx) hf

theorem tilt_test (h : 0 < p.av q) {f : X → ℝ} (hf : (tilt p q hq).Supports f) :
    0 < p.av f ∧ (tilt p q hq).av (fun x => log (f x)) ≤ log (p.av f) +
      ((tilt p q hq).av (fun x => log (q x)) - log (p.av q)) := by
  let t := tilt p q hq
  have s (x : X) (hx : 0 < t.p x) : 0 < p.p x ∧ 0 < q x := (tilt_pos h x).mp hx
  have e : t.av (fun x => log (t.p x)) =
      t.av (fun x => log (p.p x) + log (q x) - log (p.av q)) := by
    apply t.av_congr
    intro x hx
    obtain ⟨a,b⟩ := s x hx
    dsimp only [t,tilt]
    rw [dif_pos h]
    exact (log_div (mul_pos a b).ne' h.ne').trans
      (congrArg (· - log (p.av q)) (log_mul a.ne' b.ne'))
  rw [Law.av_sub,Law.av_add,Law.av_const] at e
  obtain ⟨a,b⟩ := variational (fun x hx => (s x hx).1) hf
  rw [e] at b
  refine ⟨a,?_⟩
  linarith

theorem tilt_cost (h : 0 < p.av q) :
    log (p.av q) ≤ (tilt p q hq).av (fun x => log (q x)) := by
  have e := (tilt_test (hq := hq) h (f := fun _ => 1)
    ⟨fun _ => zero_le_one,fun _ _ => zero_lt_one⟩).2
  simp only [Law.av_const,log_one,zero_add] at e
  exact sub_nonneg.mp e

end FormalResearch.Discrete.Paths
