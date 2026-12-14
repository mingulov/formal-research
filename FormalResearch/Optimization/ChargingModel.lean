import FormalResearch.Optimization.ChargingCompact
import FormalResearch.Optimization.ChargingLift

/-!
# Two information contracts and their optimizer guarantees

A deterministic controller gives one trajectory for each message. The only
dependence of that trajectory on the undisclosed demand is truncation when
delivery completes. The two contracts differ in exactly the guard required
from both the controller and the informed comparator.
-/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

variable {w : ℝ} {K : ℕ}

inductive Contract where
  | actual
  | cap

def lower : Contract → ℝ → ℝ
  | .actual, y => y
  | .cap, _ => 0

def Within (p : Params) (d : ℝ) : Prop := 0 < d ∧ d ≤ p.F

/-- Relaxation permits arbitrary post-reserve rates in [0,1]. It contains
the entire original comparator class. Physical optima will attain it. -/
def Allowed (p : Params) (c : Contract) (d : ℝ) (q : Path) : Prop :=
  ∃ s, Band p (lower c d) d 0 s q

def Meets (p : Params) (c : Contract) (xs : Tariff) (w d : ℝ) (q : Path) : Prop :=
  Allowed p c d (clip d q) ∧
  ∀ r, Allowed p c d r → bill (clip d q) 0 xs ≤ bill r 0 xs + w

def Guarantees (p : Params) (c : Contract) (w : ℝ) (encode : ℝ → Fin K) : Prop :=
  ∀ xs, Grid 0 p.F xs → ∃ plan : Fin K → Path, (∀ i, Physical p (plan i)) ∧
    ∀ d, Within p d → Meets p c xs w d (plan (encode d))

/-- Lower bounds use *physical* exact-demand comparators, even against
controllers allowed to use the relaxed model, with the tariff already known. -/
def Defeats (p : Params) (c : Contract) (xs : Tariff) (w : ℝ)
    (encode : ℝ → Fin K) (plan : Fin K → Path) : Prop :=
  (∀ d, Within p d → Allowed p c d (clip d (plan (encode d)))) →
  ∃ d, Within p d ∧ ∃ q, Allowed p c d q ∧ Physical p q ∧
    bill q 0 xs + w ≤ bill (clip d (plan (encode d))) 0 xs

variable {c : Contract}

theorem lower_bounds (c : Contract) (hd : 0 ≤ d) :
    0 ≤ lower c d ∧ lower c d ≤ d := by
  cases c <;> simp [lower,hd]

/-- A nonzero internal pause needs the reserve already in hand. -/
theorem Flow.pause (hq : Flow p U s q) (ha : s ≤ a) (hab : a < b) (stop : q a = q b) :
    reserve p U ≤ q a := by
  have g := hq.ready a b hab.le
  rw [ramp_eq ha,ramp_eq (ha.trans hab.le),← stop] at g
  rcases min_le_iff.mp g with h | h
  · exact h
  · have := mul_pos p.βpos (show 0 < b-s-(a-s) by linarith)
    linarith

/-- Even if this restart never happens, every later unplug remains safe. -/
theorem Flow.failed_restart (hq : Flow p U s q) (ha : s ≤ a) (hab : a < b)
    (stop : q a = q b) (hd : 0 ≤ d) (hu : d ≤ U) (t : ℝ) :
    min t d - p.δ*d ≤ clip d q a := by
  have h : min t d - p.δ*d ≤ reserve p d := by
    unfold reserve
    linarith [min_le_right t d]
  exact h.trans (le_min (reserve_le _ hd) ((reserve_mono p hu).trans (hq.pause ha hab stop)))

theorem benchmark_attained (p : Params) (c : Contract) (xs : Tariff) (h : Within p d) :
    ∃ q, Allowed p c d q ∧ Physical p q ∧
      ∀ r, Allowed p c d r → bill q 0 xs ≤ bill r 0 xs := by
  obtain ⟨s,q,safe,phys,best⟩ :=
    optimal_band p xs (lower_bounds c h.1.le).1 h.1.le h.2 h.1.le
  refine ⟨q,⟨s,safe⟩,phys,?_⟩
  rintro r ⟨a,hr⟩
  exact best a r hr

theorem immediate_bound (g : Grid 0 p.F xs) (c : Contract) (h : Within p d)
    (hr : min (p.δ*d) (p.F-d) ≤ w) :
    Allowed p c d (full d) ∧
      ∀ r, Allowed p c d r → bill (full d) 0 xs ≤ bill r 0 xs + w := by
  obtain ⟨low,high⟩ := lower_bounds c h.1.le
  refine ⟨⟨0,full_band p h.1.le h.2 h.1.le low⟩,?_⟩
  rintro r ⟨s,hq⟩
  exact (g.full_bound hq.toFlow (hq.guard d high le_rfl) h.1.le h.2).trans
    (add_le_add_right hr _)

theorem extreme_policy (g : Grid 0 p.F xs) (c : Contract) (h : Within p d)
    (hr : p.δ*d ≤ w ∨ p.F-w ≤ d) :
    Meets p c xs w d (full p.F) := by
  unfold Meets
  rw [clip_full h.2]
  exact immediate_bound g c h (min_le_iff.mpr (hr.imp_right (fun k => by linarith)))

theorem middle_policy (g : Grid 0 p.F xs) (hl : 0 ≤ L)
    (hlu : L ≤ U) (hf : U ≤ p.F) (width : U-L ≤ w) :
    ∃ q, Physical p q ∧ ∀ d, Within p d → L ≤ d → d ≤ U →
      Meets p .actual xs w d q := by
  obtain ⟨s,q,safe,phys,best⟩ :=
    optimal_band p xs hl (hl.trans hlu) hf (hl.trans hlu)
  refine ⟨q,phys,?_⟩
  intro d h low high
  refine ⟨⟨s,safe.clipped low h.1.le high⟩,?_⟩
  rintro r ⟨a,hr⟩
  have guard : Guard p d r := hr.guard d le_rfl le_rfl
  have extra : p.δ*(d-L) ≤ w := by
    linarith [mul_le_mul_of_nonneg_right p.δlt.le (sub_nonneg.mpr low)]
  obtain ⟨b,z,hz,cost⟩ := middle_lift g hr.toFlow guard h.1 hl high hf
    (by linarith : U-d ≤ w) extra
  exact (g.clip_le safe.move d).trans ((best b z hz).trans cost)

theorem cap_policy (g : Grid 0 p.F xs) (hb : 0 ≤ B)
    (hbu : B ≤ U) (hf : U ≤ p.F) (front : p.δ*B ≤ w) :
    ∃ q, Physical p q ∧ ∀ d, Within p d → d ≤ U → (d ≤ B ∨ U-d ≤ w) →
      Meets p .cap xs w d q := by
  obtain ⟨s,q,safe,phys,best⟩ :=
    optimal_band p xs (le_refl 0) (hb.trans hbu) hf hbu
  refine ⟨q,phys,?_⟩
  intro d h high room
  rcases le_total d B with small | large
  · unfold Meets
    rw [safe.front_clip small]
    exact immediate_bound g .cap h ((min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left small p.δpos.le).trans front))
  refine ⟨⟨s,safe.clipped le_rfl h.1.le high⟩,?_⟩
  rintro r ⟨a,hr⟩
  rcases room with small | room
  · rw [safe.front_clip small]
    exact (immediate_bound g .cap h ((min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left small p.δpos.le).trans front))).2 r ⟨a,hr⟩
  obtain ⟨z,hz,cost⟩ := cap_lift g hr h.1 hb large high hf room front
  exact (g.clip_le safe.move d).trans ((best 0 z hz).trans cost)


end FormalResearch.Optimization.Charging
