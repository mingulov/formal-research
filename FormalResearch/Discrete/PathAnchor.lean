import FormalResearch.Discrete.PathEntropy

/-!
# Paying for a shared anchor exactly

A variational estimate for a joint test costs one anchor and the
conditional link estimate. If the link coefficient w is at least one,
the anchor entropy cancels. Tests ignoring the anchor work even for
w = 0. No density-dependent constants or limits are involved.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Variational relative-entropy estimate for a single test. -/
def Budget (p t : Law X) (f : X → ℝ) (cost : ℝ) : Prop :=
  0 < p.av f ∧ t.av (fun x => log (f x)) ≤ log (p.av f) + cost

variable {p : Law X} {q : X → ℝ} {hq : ∀ x, 0 ≤ q x} {k : X → Law Y}

theorem tilt_pay (h : 0 < p.av q) {w fee a : ℝ} (hw : fee ≤ w)
    (F G : X → ℝ)
    (step : ∀ x, 0 < (tilt p q hq).p x → F x ≤ G x - w*log (q x))
    (base : (tilt p q hq).av G ≤ a + fee * ((tilt p q hq).av
      (fun x => log (q x)) - log (p.av q))) :
    (tilt p q hq).av F ≤ a - w * log (p.av q) := by
  have cmp := av_support_le (tilt p q hq) (g := fun x => G x - w*log (q x)) step
  rw [Law.av_sub,Law.av_scale] at cmp
  linarith only [base,cmp,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (tilt_cost (hq := hq) h))]

theorem anchor_joint (h : 0 < p.av q) (b : Law Y) {w : ℝ} (hw : 1 ≤ w)
    (f : X × Y → ℝ) (nn : ∀ z, 0 ≤ f z)
    (step : ∀ x, 0 < (tilt p q hq).p x →
      Budget b (k x) (fun y => f (x,y)) (-(w*log (q x)))) :
    Budget (p.independent b) (draw (tilt p q hq) k) f (-(w*log (p.av q))) := by
  let g (x : X) := b.av (fun y => f (x,y))
  have hs : (tilt p q hq).Supports g :=
    ⟨fun x => av_nn b (fun y => nn (x,y)),fun x hx => (step x hx).1⟩
  obtain ⟨a,c⟩ := tilt_test h hs
  unfold Budget
  rw [Law.independent_av,draw_av]
  refine ⟨a,?_⟩
  rw [← sub_eq_add_neg]
  refine tilt_pay h hw _ (fun x => log (g x)) ?_ ?_
  · intro x hx
    rw [sub_eq_add_neg]
    exact (step x hx).2
  rw [one_mul]
  exact c

theorem anchor_earlier (h : 0 < p.av q) (b : Law Y) {w : ℝ} (hw : 0 ≤ w)
    (f : Y → ℝ)
    (step : ∀ x, 0 < (tilt p q hq).p x → Budget b (k x) f (-(w*log (q x)))) :
    Budget b ((draw (tilt p q hq) k).map Prod.snd) f (-(w*log (p.av q))) := by
  obtain ⟨x,hx⟩ := (tilt p q hq).exists_pos
  refine ⟨(step x hx).1,?_⟩
  rw [Law.av_map,draw_av,← sub_eq_add_neg]
  refine tilt_pay h hw _ (fun _ => log (b.av f)) ?_ ?_
  · intro z hz
    rw [sub_eq_add_neg]
    exact (step z hz).2
  simp [Law.av_const]

def allowed (B : Y → X → Prop) (p : Law X) (y : Y) := p.mass (B y)

omit [Fintype Y] in
theorem allowed_pos {B : Y → X → Prop} {x : X} {y : Y} (hx : 0 < p.p x) (hb : B y x) :
    0 < allowed B p y :=
  hx.trans_le ((p.mass_single x).symm.trans_le (p.mass_le (by rintro _ rfl; exact hb)))

def extensionTest (B : Y → X → Prop) (p : Law X) (z : X × Y) :=
  if B z.2 z.1 then (allowed B p z.2)⁻¹ else 0

omit [Fintype Y] in
theorem extension_nn (B : Y → X → Prop) (p : Law X) (z : X × Y) :
    0 ≤ extensionTest B p z := by
  unfold extensionTest
  split
  · exact inv_nonneg.mpr (p.mass_nonneg _)
  exact le_rfl

theorem extension_base (B : Y → X → Prop) (p : Law X) (b : Law Y) :
    (p.independent b).av (extensionTest B p) ≤ 1 := by
  rw [Law.independent_av,p.av_comm b (fun x y => extensionTest B p (x,y))]
  apply b.av_bound
  intro y
  have e : p.av (fun x => extensionTest B p (x,y)) =
      (allowed B p y)⁻¹ * allowed B p y := by
    unfold allowed Law.mass
    rw [← Law.av_scale]
    apply p.av_congr
    intro x _
    by_cases h : B y x <;> simp [h,extensionTest,allowed,Law.mass]
  rw [e]
  by_cases a : allowed B p y = 0
  · simp [a]
  rw [inv_mul_cancel₀ a]

theorem extension_budget {t : Law (X × Y)} (b : Law Y) {B : Y → X → Prop} {c : ℝ}
    (good : ∀ z, 0 < t.p z → B z.2 z.1)
    (test : Budget (p.independent b) t (extensionTest B p) c) :
    (t.map Prod.snd).av (fun y => -log (allowed B p y)) ≤ c := by
  have e : (t.map Prod.snd).av (fun y => -log (allowed B p y)) =
      t.av (fun z => log (extensionTest B p z)) := by
    rw [Law.av_map]
    exact t.av_congr fun z hz => by rw [extensionTest,if_pos (good z hz),log_inv]
  rw [e]
  exact test.2.trans (add_le_of_nonpos_left (log_nonpos test.1.le (extension_base B p b)))

end FormalResearch.Discrete.Paths
