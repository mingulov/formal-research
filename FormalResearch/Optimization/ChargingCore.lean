import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Continuous charging with completion-only feedback

Use energy-time (full rate = 1). F is the deadline and full capacity,
δ is the tolerated shortfall fraction, β the active rate floor.
Tariffs are arbitrary finite sequences of endpoints and prices in [0,1].
All cumulative paths are extended by zero before time 0 and kept at their
completed demand beyond F. No price-grid or positive demand floor is assumed.
-/

noncomputable section
namespace FormalResearch.Optimization.Charging

structure Params where
  F : ℝ
  δ : ℝ
  β : ℝ
  pos : 0 < F
  δpos : 0 < δ
  δlt : δ < 1
  βpos : 0 < β
  βle : β ≤ 1

abbrev Path := ℝ → ℝ
abbrev Tariff := List (ℝ × ℝ)

def ramp (s : ℝ) : Path := fun t => max 0 (t-s)
def clip (d : ℝ) (q : Path) : Path := fun t => min d (q t)
def full (d : ℝ) := clip d (ramp 0)
def reserve (p : Params) (d : ℝ) := (1-p.δ)*d

/-- Motion between any two times: no reverse flow, rate at most one. -/
def Moves (q : Path) :=
  ∀ a b, a ≤ b → q a ≤ q b ∧ q b - q a ≤ b-a

/-- After the reliable first start s there can be no gap before reaching the
reserve A. While below it, every time increment carries at least β times
its duration. A permanent failed restart thereafter cannot lose more than
the permitted shortfall. After reserve the floor is imposed by Physical. -/
def Ready (p : Params) (A s : ℝ) (q : Path) :=
  ∀ a b, a ≤ b → min A (q a + p.β * (ramp s b - ramp s a)) ≤ q b

/-- True-demand early unplug safety, stated at every real time, not just knots. -/
def Guard (p : Params) (d : ℝ) (q : Path) :=
  ∀ t, min t d - p.δ*d ≤ q t

/-- A common trajectory to U. The actual service at demand d ≤ U is clip d q.
This relation temporarily relaxes the post-reserve rate floor for optimization;
the executable envelope below will restore it without changing the bill. -/
structure Flow (p : Params) (U s : ℝ) (q : Path) : Prop where
  start : 0 ≤ s
  horizon : s ≤ p.F
  finish : q p.F = U
  range : ∀ t, 0 ≤ q t ∧ q t ≤ U
  delay : ∀ t, q t ≤ ramp s t
  move : Moves q
  ready : Ready p (reserve p U) s q

/-- Cover a demand interval [L,U]. B optionally forces immediate full service
through B. L=0 is the cap contract, L=U the true-demand comparator. -/
structure Band (p : Params) (L U B s : ℝ) (q : Path) : Prop extends Flow p U s q where
  guard : ∀ d, L ≤ d → d ≤ U → Guard p d q
  front : ∀ t, t ≤ B → t ≤ q t

/-- Valid tariff cells tile the entire horizon. Degenerate cells are harmless. -/
inductive Grid : ℝ → ℝ → Tariff → Prop where
  | nil (l : ℝ) : Grid l l []
  | cons {l t r a : ℝ} {xs : Tariff} (lt : l ≤ t) (low : 0 ≤ a) (high : a ≤ 1)
      (rest : Grid t r xs) : Grid l r ((t,a)::xs)

def bill (q : Path) (l : ℝ) : Tariff → ℝ
  | [] => 0
  | (t,a)::xs => a*(q t-q l) + bill q t xs

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

theorem ramp_mono (s : ℝ) (hab : a ≤ b) : ramp s a ≤ ramp s b :=
  max_le_max le_rfl (sub_le_sub_right hab _)

theorem ramp_speed (s : ℝ) (hab : a ≤ b) : ramp s b - ramp s a ≤ b-a := by
  apply (max_sub_max_le_max _ _ _ _).trans
  exact max_le (by linarith) (by linarith)

theorem ramp_moves (s : ℝ) : Moves (ramp s) :=
  fun _ _ hab => ⟨ramp_mono s hab,ramp_speed s hab⟩

theorem ramp_nonneg (s t : ℝ) : 0 ≤ ramp s t := le_max_left _ _

theorem ramp_zero (ht : t ≤ s) : ramp s t = 0 := max_eq_left (sub_nonpos.mpr ht)

theorem ramp_eq (ht : s ≤ t) : ramp s t = t-s := max_eq_right (sub_nonneg.mpr ht)

theorem ramp_le (hs : 0 ≤ s) (ht : 0 ≤ t) : ramp s t ≤ t :=
  max_le ht (by linarith)

theorem ramp_early (hab : a ≤ b) (t : ℝ) : ramp b t ≤ ramp a t :=
  max_le_max le_rfl (sub_le_sub_left hab _)

theorem ramp_difference (hab : a ≤ b) (t : ℝ) : ramp a t - ramp b t ≤ b-a := by
  apply (max_sub_max_le_max _ _ _ _).trans
  exact max_le (by linarith) (by linarith)

theorem ramp_early_incr (hab : a ≤ b) (hst : s ≤ t) :
    ramp b t - ramp b s ≤ ramp a t - ramp a s := by
  rcases le_total s b with h | h
  · rw [ramp_zero h,sub_zero]
    rcases le_total t b with k | k
    · rw [ramp_zero k]; exact sub_nonneg.mpr (ramp_mono a hst)
    · rw [ramp_eq k,ramp_eq (hab.trans k)]
      have := ramp_difference hab s
      rw [ramp_zero h] at this
      linarith
  · rw [ramp_eq h,ramp_eq (h.trans hst),ramp_eq (hab.trans h),ramp_eq (hab.trans (h.trans hst))]
    linarith

theorem Moves.min (hq : Moves q) (hr : Moves r) : Moves (fun t => min (q t) (r t)) := by
  intro a b hab
  obtain ⟨qm,qs⟩ := hq a b hab
  obtain ⟨rm,rs⟩ := hr a b hab
  refine ⟨min_le_min qm rm,?_⟩
  apply sub_le_iff_le_add.mpr
  rw [← min_add_add_left]
  exact min_le_min (by linarith) (by linarith)

theorem Moves.const (d : ℝ) : Moves (fun _ => d) :=
  fun _ _ h => ⟨le_rfl,by linarith⟩

theorem Ready.min (hq : Ready p A s q) (hr : Ready p A s r) :
    Ready p A s (fun t => min (q t) (r t)) := by
  intro a b hab
  refine le_min ?_ ?_
  · exact (min_le_min le_rfl (add_le_add_left (min_le_left _ _) _)).trans (hq _ _ hab)
  · exact (min_le_min le_rfl (add_le_add_left (min_le_right _ _) _)).trans (hr _ _ hab)

theorem Ready.const (h : A ≤ U) : Ready p A s (fun _ => U) :=
  fun _ _ _ => (min_le_left _ _).trans h

theorem Ready.ramp (p : Params) (A s : ℝ) : Ready p A s (ramp s) := by
  intro a b hab
  apply (min_le_right _ _).trans
  have := mul_le_mul_of_nonneg_right p.βle (sub_nonneg.mpr (ramp_mono s hab))
  linarith

theorem reserve_le (p : Params) (hd : 0 ≤ d) : reserve p d ≤ d := by
  unfold reserve
  nlinarith [p.δpos]

theorem reserve_mono (p : Params) (h : d ≤ U) : reserve p d ≤ reserve p U :=
  mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.δlt.le)

theorem Flow.zero (hq : Flow p U s q) : q 0 = 0 :=
  le_antisymm ((hq.delay _).trans (ramp_zero hq.start).le) (hq.range _).1

theorem Flow.speed (hq : Flow p U s q) (ht : 0 ≤ t) : q t ≤ t :=
  (hq.delay _).trans (ramp_le hq.start ht)

theorem Flow.deadline (hq : Flow p U s q) : U ≤ p.F-s := by
  have h := hq.delay p.F
  rw [hq.finish,ramp_eq hq.horizon] at h
  exact h

theorem Flow.prestart (hq : Flow p U s q) (ht : t ≤ s) : q t = 0 :=
  le_antisymm ((hq.delay _).trans (ramp_zero ht).le) (hq.range _).1

theorem Flow.start_budget (hq : Flow p d s q) (hd : 0 < d) (guard : Guard p d q) :
    s ≤ p.δ*d := by
  have g := guard s
  rw [hq.prestart le_rfl] at g
  rcases min_le_iff.mp (sub_nonpos.mp g) with h | h
  · exact h
  · nlinarith [p.δlt]

theorem Band.immediate (hq : Band p 0 d B s q) (hd : 0 < d) : s = 0 := by
  apply le_antisymm _ hq.start
  by_contra ht
  have lo : 0 < min s d := lt_min (lt_of_not_ge ht) hd
  have g := hq.guard (min s d) lo.le (min_le_right _ _) s
  rw [hq.prestart le_rfl,min_eq_right (min_le_left _ _)] at g
  nlinarith [p.δlt]

theorem Flow.gain (hq : Flow p U s q) (h : a ≤ s) :
    Monotone (fun t => ramp a t - q t) := by
  intro u v huv
  dsimp only
  by_cases hu : u ≤ s
  · rw [hq.prestart hu,sub_zero]
    by_cases hv : v ≤ s
    · rw [hq.prestart hv,sub_zero]
      exact ramp_mono _ huv
    have := hq.delay v
    rw [ramp_eq (le_of_not_ge hv)] at this
    have hu' := ramp_difference h u
    rw [ramp_zero hu] at hu'
    rw [ramp_eq (h.trans (le_of_not_ge hv))]
    linarith
  · have g := (hq.move u v huv).2
    have h' := h.trans (le_of_not_ge hu)
    rw [ramp_eq h',ramp_eq (h'.trans huv)]
    linarith

theorem Flow.clipped (hq : Flow p U s q) (hd : 0 ≤ d) (h : d ≤ U) :
    Flow p d s (clip d q) := by
  refine ⟨hq.start,hq.horizon,by simp [clip,hq.finish,min_eq_left h],
    fun t => ⟨le_min hd (hq.range t).1,min_le_left _ _⟩,
    fun t => (min_le_right _ _).trans (hq.delay t),(Moves.const d).min hq.move,?_⟩
  apply (Ready.const (reserve_le p hd)).min
  intro a b hab
  exact (min_le_min (reserve_mono p h) le_rfl).trans (hq.ready _ _ hab)

theorem Band.clipped (hq : Band p L U B s q) {l : ℝ} (hl : L ≤ l)
    (hd : 0 ≤ d) (h : d ≤ U) : Band p l d 0 s (clip d q) := by
  have f := hq.toFlow.clipped hd h
  refine ⟨f,?_,fun t ht => ht.trans (f.range t).1⟩
  intro e he he' t
  refine le_min ?_ (hq.guard e (hl.trans he) (he'.trans h) _)
  have := min_le_right t e
  by_cases g : 0 ≤ e
  · nlinarith [p.δpos]
  · nlinarith [p.δlt]

theorem full_flow (p : Params) (hd : 0 ≤ d) (h : d ≤ p.F) :
    Flow p d 0 (full d) := by
  refine ⟨le_rfl,p.pos.le,?_,fun t => ⟨le_min hd (ramp_nonneg _ _),min_le_left _ _⟩,
    fun _ => min_le_right _ _,(Moves.const d).min (ramp_moves 0),
    (Ready.const (reserve_le p hd)).min (Ready.ramp p _ 0)⟩
  unfold full clip
  rw [ramp_eq p.pos.le, sub_zero, min_eq_left h]

theorem full_band (p : Params) (hd : 0 ≤ U) (h : U ≤ p.F) (hB : B ≤ U) (hl : 0 ≤ L) :
    Band p L U B 0 (full U) := by
  refine ⟨full_flow p hd h,?_,?_⟩
  · intro d hlo hhi t
    have p₀ := mul_nonneg p.δpos.le (hl.trans hlo)
    refine le_min ?_ ?_
    · linarith [min_le_right t d]
    · apply le_max_of_le_right
      linarith [min_le_left t d]
  · intro t ht
    exact le_min (ht.trans hB) (le_max_of_le_right (by linarith : t ≤ t - 0))

theorem clip_full (hd : d ≤ U) : clip d (full U) = full d := by
  funext t
  simp only [clip,full,← min_assoc,min_eq_left hd]

/-- Every extra purchased unit costs at most one if purchases only increase
cellwise. The proof telescopes over arbitrary real cell endpoints. -/
theorem Grid.increased (g : Grid a b xs) (inc : Monotone (fun t => q t - r t)) :
    bill q a xs ≤ bill r a xs + (q b - r b) - (q a - r a) := by
  induction g with
  | nil => simp [bill]
  | @cons l t endT price ys h _ hp _ ih =>
    rw [bill,bill]
    have m : q l - r l ≤ q t - r t := inc h
    have := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr m)
    linarith

theorem Grid.reduced (g : Grid a b xs) (inc : Monotone (fun t => q t - r t)) :
    bill r a xs ≤ bill q a xs := by
  induction g with
  | nil => exact le_rfl
  | @cons l t endT price ys h hp _ _ ih =>
    rw [bill,bill]
    have m : q l - r l ≤ q t - r t := inc h
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hp) ih

theorem Grid.clip_le (g : Grid a b xs) (hq : Moves q) (d : ℝ) :
    bill (clip d q) a xs ≤ bill q a xs := by
  apply g.reduced
  intro u v huv
  dsimp only
  have h := (hq u v huv).1
  unfold clip
  by_cases hd : d ≤ q u
  · rw [min_eq_left hd,min_eq_left (hd.trans h)]
    exact sub_le_sub_right h _
  · rw [min_eq_right (le_of_not_ge hd),sub_self]
    exact sub_nonneg.mpr (min_le_right _ _)

/-- Immediate service can lose no more than both the tolerated deficit and
the spare horizon. This is the reason a *single* label works for both tails. -/
theorem Grid.full_bound (g : Grid 0 p.F xs) (hq : Flow p d s q) (guard : Guard p d q)
    (hd : 0 ≤ d) (hf : d ≤ p.F) :
    bill (full d) 0 xs ≤ bill q 0 xs + min (p.δ*d) (p.F-d) := by
  have mono : Monotone (fun t => full d t - clip (q d) q t) := by
    intro u v huv
    dsimp only
    rcases le_total v d with h | h
    · unfold full clip
      have cancel (t : ℝ) (ht : t ≤ d) :
          min d (ramp 0 t) - min (q d) (q t) = ramp 0 t - q t := by
        rw [min_eq_right (hq.move _ _ ht).1]
        rw [min_eq_right (show ramp 0 t ≤ d from max_le hd (by linarith))]
      rw [cancel u (huv.trans h),cancel v h]
      exact hq.gain hq.start huv
    · have eq (t : ℝ) (ht : d ≤ t) : full d t - clip (q d) q t = d - q d := by
        unfold full clip
        rw [min_eq_left (hq.move _ _ ht).1,ramp_eq (hd.trans ht),sub_zero,min_eq_left ht]
      rw [eq v h]
      rcases le_total d u with hu | hu
      · exact (eq u hu).le
      · unfold full clip
        rw [min_eq_right (hq.move _ _ hu).1,
          min_eq_right (show ramp 0 u ≤ d from max_le hd (by linarith))]
        have hgain := hq.gain hq.start hu
        dsimp only at hgain
        rw [ramp_eq hd,sub_zero] at hgain
        exact hgain
  have total := g.increased mono
  have cheap := g.clip_le hq.move (q d)
  have data := full_flow p hd hf
  have head := hq.clipped (hq.range d).1 (hq.range d).2
  rw [data.finish,data.zero,head.finish,head.zero] at total
  have stop := (hq.move _ _ hf).2
  rw [hq.finish] at stop
  have safe := guard d
  rw [min_self] at safe
  have bound : d - q d ≤ min (p.δ*d) (p.F-d) := le_min (by linarith) (by linarith)
  linarith

end FormalResearch.Optimization.Charging
