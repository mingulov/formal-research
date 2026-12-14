import FormalResearch.Optimization.ChargingCore

/-!
# Finite-rate realization

An executable schedule is finitely piecewise affine with rates 0, β or 1.
We track a finite list of available lines to prove closure under pointwise
minimum and maximum, adding all pairwise crossings to the possible knots.
-/

noncomputable section
namespace FormalResearch.Optimization.Charging

abbrev Line := ℝ × ℝ
def eval (l : Line) (t : ℝ) := l.1*t + l.2
def crossing (l m : Line) := (m.2-l.2)/(l.1-m.1)

def Physical (p : Params) (q : Path) : Prop :=
  ∃ (cuts : List ℝ) (ls : List Line),
    (∀ l ∈ ls, l.1 = 0 ∨ l.1 = p.β ∨ l.1 = 1) ∧
    ∀ a b, a < b → (∀ t ∈ cuts, ¬(a < t ∧ t < b)) →
      ∃ l ∈ ls, ∀ t, a ≤ t → t ≤ b → q t = eval l t

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

theorem Physical.rate (h : Physical p q) :
    ∃ cuts : List ℝ, ∀ a b, a < b → (∀ t ∈ cuts, ¬(a < t ∧ t < b)) →
      (q b = q a ∨ p.β*(b-a) ≤ q b - q a ∧ q b - q a ≤ b-a) := by
  obtain ⟨cuts,ls,slopes,pieces⟩ := h
  refine ⟨cuts,?_⟩
  intro a b hab avoid
  obtain ⟨l,hl,e⟩ := pieces a b hab avoid
  rw [e a le_rfl hab.le,e b hab.le le_rfl,eval,eval]
  have hβ := mul_le_mul_of_nonneg_right p.βle (sub_nonneg.mpr hab.le)
  rcases slopes l hl with g | g | g
  · left; rw [g,zero_mul,zero_mul]
  · right; rw [g]; constructor <;> linarith
  · right; rw [g]; constructor <;> linarith

theorem no_switch {l m : Line} (hs : m.1 ≤ l.1)
    (miss : ¬(a < crossing l m ∧ crossing l m < b)) :
    (∀ t, a ≤ t → t ≤ b → eval l t ≤ eval m t) ∨
    (∀ t, a ≤ t → t ≤ b → eval m t ≤ eval l t) := by
  rcases hs.eq_or_lt with he | ht
  · rcases le_total l.2 m.2 with g | g
    · left; intro t _ _; unfold eval; rw [he]; exact add_le_add_right g _
    · right; intro t _ _; unfold eval; rw [he]; exact add_le_add_right g _
  have den := sub_pos.mpr ht
  by_cases h : a < crossing l m
  · have hb := le_of_not_gt fun g => miss ⟨h,g⟩
    left
    intro t _ htb
    have := (le_div_iff₀ den).mp (htb.trans hb)
    unfold eval
    linarith
  · right
    intro t hat _
    have := (div_le_iff₀ den).mp ((le_of_not_gt h).trans hat)
    unfold eval
    linarith

theorem Physical.combine (hq : Physical p q) (hr : Physical p r) (op : ℝ → ℝ → ℝ)
    (lower : (∀ x y, x ≤ y → op x y = x) ∨ (∀ x y, x ≤ y → op x y = y))
    (upper : (∀ x y, y ≤ x → op x y = x) ∨ (∀ x y, y ≤ x → op x y = y)) :
    Physical p (fun t => op (q t) (r t)) := by
  obtain ⟨cq,lq,sq,pq⟩ := hq
  obtain ⟨cr,lr,sr,pr⟩ := hr
  let lines := lq ++ lr
  let extra := lines.flatMap fun l => lines.map fun m => crossing l m
  refine ⟨cq ++ cr ++ extra,lines,?_,?_⟩
  · intro l hl
    exact (List.mem_append.mp hl).elim (sq l) (sr l)
  intro a b hab avoid
  obtain ⟨l,hl,el⟩ := pq a b hab (fun t ht =>
    avoid t (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ht)))))
  obtain ⟨m,hm,em⟩ := pr a b hab (fun t ht =>
    avoid t (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ht)))))
  have ll : l ∈ lines := List.mem_append.mpr (.inl hl)
  have mm : m ∈ lines := List.mem_append.mpr (.inr hm)
  have no (x y : Line) (hx : x ∈ lines) (hy : y ∈ lines) :
      ¬(a < crossing x y ∧ crossing x y < b) :=
    avoid _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)))
  have order : (∀ t, a ≤ t → t ≤ b → eval l t ≤ eval m t) ∨
      (∀ t, a ≤ t → t ≤ b → eval m t ≤ eval l t) := by
    rcases le_total m.1 l.1 with h | h
    · exact no_switch h (no l m ll mm)
    · exact (no_switch h (no m l mm ll)).symm
  rcases order with g | g
  · rcases lower with o | o
    · exact ⟨l,ll,fun t ha hb => by dsimp only; rw [el t ha hb,em t ha hb,o _ _ (g t ha hb)]⟩
    · exact ⟨m,mm,fun t ha hb => by dsimp only; rw [el t ha hb,em t ha hb,o _ _ (g t ha hb)]⟩
  · rcases upper with o | o
    · exact ⟨l,ll,fun t ha hb => by dsimp only; rw [el t ha hb,em t ha hb,o _ _ (g t ha hb)]⟩
    · exact ⟨m,mm,fun t ha hb => by dsimp only; rw [el t ha hb,em t ha hb,o _ _ (g t ha hb)]⟩

theorem Physical.min (hq : Physical p q) (hr : Physical p r) :
    Physical p (fun t => min (q t) (r t)) :=
  hq.combine hr Min.min (.inl (fun _ _ => min_eq_left)) (.inr (fun _ _ => min_eq_right))

theorem Physical.max (hq : Physical p q) (hr : Physical p r) :
    Physical p (fun t => max (q t) (r t)) :=
  hq.combine hr Max.max (.inr (fun _ _ => max_eq_right)) (.inl (fun _ _ => max_eq_left))

theorem Physical.affine (p : Params) (l : Line) (hl : l.1 = 0 ∨ l.1 = p.β ∨ l.1 = 1) :
    Physical p (eval l) := by
  refine ⟨[],[l],?_,fun _ _ _ _ => ⟨l,by simp,fun _ _ _ => rfl⟩⟩
  simpa using hl

theorem Physical.const (p : Params) (c : ℝ) : Physical p (fun _ => c) := by
  simpa [eval,show eval (0,c) = (fun _ : ℝ => c) by funext t; simp [eval]]
    using Physical.affine p (0,c) (.inl rfl)

theorem Physical.fast (p : Params) (c : ℝ) : Physical p (fun t => t+c) := by
  have eq : eval (1,c) = (fun t => t+c) := by funext t; simp [eval]
  rw [← eq]
  exact Physical.affine p _ (.inr (.inr rfl))

theorem Physical.ramp (p : Params) (s : ℝ) : Physical p (ramp s) := by
  change Physical p (fun t => Max.max 0 (t-s))
  simpa only [sub_eq_add_neg] using (Physical.const p 0).max (Physical.fast p (-s))

theorem Physical.clip (hq : Physical p q) (d : ℝ) : Physical p (clip d q) :=
  (Physical.const p d).min hq

theorem Physical.full (p : Params) (d : ℝ) : Physical p (full d) :=
  (Physical.ramp p 0).clip d

/-- Motion and reserve conditions are stable under a pointwise maximum. -/
theorem Moves.max (hq : Moves q) (hr : Moves r) : Moves (fun t => max (q t) (r t)) := by
  intro u v huv
  exact ⟨max_le_max (hq u v huv).1 (hr u v huv).1,
    (max_sub_max_le_max _ _ _ _).trans (max_le (hq u v huv).2 (hr u v huv).2)⟩

theorem Ready.max (hq : Ready p A s q) (hr : Ready p A s r) :
    Ready p A s (fun t => max (q t) (r t)) := by
  intro u v huv
  dsimp only
  rcases le_total (q u) (r u) with h | h
  · rw [max_eq_right h]
    exact (hr u v huv).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (hq u v huv).trans (le_max_left _ _)

/-- Upper barrier through one observed knot (k,v). When v is below reserve,
enforce the active floor backward to the start; otherwise a flat past is
permitted. Both cases allow full-rate progress to the right of k. -/
def barrier (p : Params) (A s k v : ℝ) : Path :=
  if v < A then fun t => max (v+(t-k)) (v+p.β*(ramp s t-ramp s k))
  else fun t => v+ramp k t

variable {k v : ℝ}

theorem barrier_physical (p : Params) (A s k v : ℝ) :
    Physical p (barrier p A s k v) := by
  unfold barrier
  split
  · apply Physical.max
    · have eq : (fun t : ℝ => v+(t-k)) = (fun t => t+(v-k)) := by funext t; linarith
      rw [eq]
      exact Physical.fast _ _
    · let c := v-p.β*ramp s k
      have eq : (fun t : ℝ => v+p.β*(ramp s t-ramp s k)) =
          (fun t => max c (eval (p.β, c-p.β*s) t)) := by
        funext t
        unfold ramp eval
        rw [mul_sub,mul_max_of_nonneg _ _ p.βpos.le,mul_zero,
          ← max_sub_sub_right,add_max]
        apply congrArg₂ Max.max <;> unfold c ramp <;> linarith
      rw [eq]
      exact (Physical.const _ _).max (Physical.affine _ _ (.inr (.inl rfl)))
  · have eq : (fun t => v+ramp k t) = (fun t => max v (t+(v-k))) := by
      funext t
      unfold ramp
      rw [add_max,add_zero,show v+(t-k) = t+(v-k) by linarith]
    rw [eq]
    exact (Physical.const _ _).max (Physical.fast _ _)

theorem barrier_moves (p : Params) (A s k v : ℝ) : Moves (barrier p A s k v) := by
  unfold barrier
  split
  · apply Moves.max
    · intro a b hab
      constructor <;> linarith
    · intro a b hab
      have r₁ := mul_le_mul_of_nonneg_left (ramp_mono s hab) p.βpos.le
      have r₂ := mul_le_mul_of_nonneg_right p.βle (sub_nonneg.mpr (ramp_mono s hab))
      constructor <;> linarith [ramp_speed s hab]
  · intro a b hab
    constructor <;> linarith [ramp_speed k hab,ramp_mono k hab]

theorem barrier_ready (p : Params) (A s k v : ℝ) : Ready p A s (barrier p A s k v) := by
  unfold barrier
  split
  · apply Ready.max
    · intro a b hab
      apply (min_le_right _ _).trans
      have := mul_le_mul_of_nonneg_right p.βle (sub_nonneg.mpr (ramp_mono s hab))
      linarith [ramp_speed s hab]
    · intro a b _
      apply (min_le_right _ _).trans
      linarith
  · next h =>
      intro a b _
      exact (min_le_left _ _).trans ((le_of_not_gt h).trans (le_add_of_nonneg_right (ramp_nonneg _ _)))

theorem barrier_touch (p : Params) (A s k v : ℝ) : barrier p A s k v k = v := by
  unfold barrier
  split <;> simp [ramp]

theorem Flow.below_barrier (hq : Flow p U s q) (k t : ℝ) :
    q t ≤ barrier p (reserve p U) s k (q k) t := by
  unfold barrier
  split
  · next lt =>
      rcases le_total k t with h | h
      · exact le_max_of_le_left (by linarith [(hq.move _ _ h).2])
      · have g := (min_le_iff.mp (hq.ready _ _ h)).resolve_left (not_le_of_gt lt)
        exact le_max_of_le_right (by linarith)
  · dsimp only
    rcases le_total k t with h | h
    · rw [ramp_eq h]
      linarith [(hq.move _ _ h).2]
    · rw [ramp_zero h,add_zero]
      exact (hq.move _ _ h).1

/-- For any finite set of price knots, realize at least the old cumulative
service everywhere and exactly the same service at the knots, using only
the rates 0, β and 1. This closes the post-reserve relaxation. -/
theorem Band.interpolate (hq : Band p L U B s q) (knots : List ℝ) :
    ∃ r, Band p L U B s r ∧ Physical p r ∧ (∀ t, q t ≤ r t) ∧ ∀ t ∈ knots, r t = q t := by
  induction knots with
  | nil =>
    have u0 : 0 ≤ U := hq.finish ▸ (hq.range p.F).1
    have major (t : ℝ) : q t ≤ clip U (ramp s) t := le_min (hq.range t).2 (hq.delay t)
    refine ⟨clip U (ramp s),?_,(Physical.ramp _ _).clip _,major,by simp⟩
    refine ⟨⟨hq.start,hq.horizon,?_,?_,fun _ => min_le_right _ _,
      (Moves.const U).min (ramp_moves s),
      (Ready.const (reserve_le _ u0)).min (Ready.ramp p _ _)⟩,
      fun d hd h t => (hq.guard d hd h t).trans (major t),
      fun t ht => (hq.front _ ht).trans (major t)⟩
    · exact le_antisymm (min_le_left _ _) (hq.finish.ge.trans (major _))
    · exact fun t => ⟨(hq.range t).1.trans (major t),min_le_left _ _⟩
  | cons k ks ih =>
    obtain ⟨r,hr,phys,major,eq⟩ := ih
    let f := barrier p (reserve p U) s k (q k)
    have maj (t : ℝ) : q t ≤ min (r t) (f t) :=
      le_min (major t) (hq.below_barrier k t)
    refine ⟨fun t => min (r t) (f t),?_,phys.min (barrier_physical _ _ _ _ _),maj,?_⟩
    · refine ⟨⟨hq.start,hq.horizon,?_,?_,fun t =>
        (min_le_left _ _).trans (hr.delay t),hr.move.min (barrier_moves _ _ _ _ _),
        hr.ready.min (barrier_ready _ _ _ _ _)⟩,
        fun d hd h t => (hq.guard d hd h t).trans (maj t),fun t ht => (hq.front _ ht).trans (maj t)⟩
      · exact le_antisymm ((min_le_left _ _).trans hr.finish.le) (hq.finish.ge.trans (maj _))
      · exact fun t => ⟨(hq.range t).1.trans (maj t),(min_le_left _ _).trans (hr.range t).2⟩
    · intro t ht
      apply le_antisymm _ (maj t)
      rcases List.mem_cons.mp ht with rfl | ht
      · exact (min_le_right _ _).trans (barrier_touch _ _ _ _ _).le
      · exact (min_le_left _ _).trans (eq t ht).le

theorem bill_congr (xs : Tariff) (eq : r a = q a)
    (h : ∀ t ∈ xs.map Prod.fst, r t = q t) : bill r a xs = bill q a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons cell xs ih =>
    obtain ⟨t,c⟩ := cell
    have ht := h t (by simp)
    rw [bill,bill,eq,ht,ih ht (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem Band.physical_bill (hq : Band p L U B s q) (xs : Tariff) :
    ∃ r, Band p L U B s r ∧ Physical p r ∧ bill r 0 xs = bill q 0 xs := by
  obtain ⟨r,hr,phys,_,eq⟩ := hq.interpolate (xs.map Prod.fst)
  exact ⟨r,hr,phys,bill_congr xs (hr.zero.trans hq.zero.symm) eq⟩

end FormalResearch.Optimization.Charging
