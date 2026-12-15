import FormalResearch.Optimization.ChargingCore

/-! Extending an exact-demand comparison plan, without dividing the tariff
into fixed slots and without imposing any relation between β and δ. -/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

variable {e : ℝ}

/-- Start at a, gain at most e on q. Clip to the new demand only at the end. -/
def lead (a e : ℝ) (q : Path) : Path := fun t => min (ramp a t) (q t + e)

theorem Moves.lead (hq : Moves q) (a e : ℝ) : Moves (lead a e q) := by
  apply (ramp_moves a).min
  intro u v huv
  exact ⟨add_le_add_left (hq u v huv).1 _,by linarith [(hq _ _ huv).2]⟩

theorem Flow.lead_gain (hq : Flow p d s q) (ha : a ≤ s) (e : ℝ) :
    Monotone (fun t => lead a e q t - q t) := by
  intro u v huv
  dsimp only [lead]
  rw [← min_sub_sub_right,← min_sub_sub_right,add_sub_cancel_left,add_sub_cancel_left]
  exact min_le_min (hq.gain ha huv) le_rfl

theorem Flow.lead_ready (hq : Flow p d s q) (ha : a ≤ s) (hs : s - a ≤ e)
    (hu : d ≤ U) (hu' : U-d ≤ e) : Ready p (reserve p U) a (lead a e q) := by
  intro u v huv
  refine le_min ?_ ?_
  · exact (min_le_min le_rfl (add_le_add_left (min_le_left _ _) _)).trans
      (Ready.ramp p _ a _ _ huv)
  rcases min_le_iff.mp (hq.ready _ _ huv) with goal | grow
  · apply (min_le_left _ _).trans
    unfold reserve at *
    linarith [mul_le_mul_of_nonneg_left hu p.δpos.le]
  apply (min_le_right _ _).trans
  by_cases early : u ≤ s
  · have step := mul_le_mul_of_nonneg_right p.βle
      (sub_nonneg.mpr (ramp_early_incr ha huv))
    have cap : lead a e q u ≤ ramp a u := min_le_left _ _
    rw [ramp_zero early] at step grow
    linarith [ramp_difference ha v,(hq.range u).1]
  · have late : s ≤ u := le_of_not_ge early
    have same : ramp a v - ramp a u = ramp s v - ramp s u := by
      rw [ramp_eq (ha.trans (late.trans huv)),ramp_eq (ha.trans late),
        ramp_eq (late.trans huv),ramp_eq late]
      linarith
    have cap : lead a e q u ≤ q u + e := min_le_right _ _
    rw [same]
    linarith

theorem Flow.lifted (hq : Flow p d s q) (ha₀ : 0 ≤ a) (ha : a ≤ s) (hs : s-a ≤ e)
    (hu : d ≤ U) (hu' : U-d ≤ e) (hf : a ≤ p.F-U) :
    Flow p U a (clip U (lead a e q)) := by
  have he : 0 ≤ e := (sub_nonneg.mpr ha).trans hs
  have hu₀ := (hq.range 0).1.trans ((hq.range 0).2.trans hu)
  refine ⟨ha₀,ha.trans hq.horizon,?_,fun t =>
    ⟨le_min hu₀ (le_min (ramp_nonneg _ _) (add_nonneg (hq.range t).1 he)),
      min_le_left _ _⟩,fun t => (min_le_right _ _).trans (min_le_left _ _),
    (Moves.const U).min (hq.move.lead _ _),
    (Ready.const (reserve_le p hu₀)).min (hq.lead_ready ha hs hu hu')⟩
  unfold clip lead
  rw [ramp_eq (ha.trans hq.horizon),hq.finish]
  exact min_eq_left (le_min (by linarith) (by linarith))

theorem Grid.lifted_bill (g : Grid 0 p.F xs) (hq : Flow p d s q)
    (ha₀ : 0 ≤ a) (ha : a ≤ s) (hs : s-a ≤ e) (U : ℝ) :
    bill (clip U (lead a e q)) 0 xs ≤ bill q 0 xs + e := by
  apply (g.clip_le (hq.move.lead _ _) _).trans
  have b := g.increased (hq.lead_gain ha e)
  have he := (sub_nonneg.mpr ha).trans hs
  have z : lead a e q 0 = 0 := by
    unfold lead
    rw [ramp_zero ha₀,hq.zero,zero_add,min_eq_left he]
  have final : lead a e q p.F ≤ q p.F + e := min_le_right _ _
  rw [z,hq.zero] at b
  linarith

theorem lifted_guard (p : Params) (hy : 0 ≤ b) (hy' : b ≤ U) (ha : a ≤ p.δ*b)
    (comp : ∀ t, min t b - p.δ*b ≤ q t + e) :
    Guard p b (clip U (lead a e q)) := by
  intro t
  refine le_min ?_ (le_min ?_ (comp _))
  · linarith [min_le_right t b,mul_nonneg p.δpos.le hy]
  · apply le_max_of_le_right
    linarith [min_le_left t b]

theorem guard_larger (h : Guard p d q) (hy : d ≤ b) (he : b-d ≤ e) :
    ∀ t, min t b - p.δ*b ≤ q t + e := by
  intro t
  have inc : min t b ≤ min t d + (b-d) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  linarith [h t,mul_le_mul_of_nonneg_left hy p.δpos.le]

/-- Comparison for fixed-demand classes. Only the exact-d guard is available. -/
theorem middle_lift (g : Grid 0 p.F xs) (hq : Flow p d s q) (guard : Guard p d q)
    (hd : 0 < d) (hl : 0 ≤ L) (hdu : d ≤ U) (hf : U ≤ p.F)
    (he : U-d ≤ e) (he' : p.δ*(d-L) ≤ e) :
    ∃ (a : ℝ) (r : Path), Band p L U 0 a r ∧ bill r 0 xs ≤ bill q 0 xs + e := by
  let a := max 0 (s-e)
  have he₀ := (sub_nonneg.mpr hdu).trans he
  have ha₀ : 0 ≤ a := le_max_left _ _
  have ha : a ≤ s := max_le hq.start (by linarith)
  have hs : s-a ≤ e := by linarith [show s-e ≤ a from le_max_right _ _]
  have stop : a ≤ p.F-U := max_le (by linarith) (by linarith [hq.deadline])
  have lift := hq.lifted ha₀ ha hs hdu he stop
  refine ⟨a,_,⟨lift,?_,fun t ht => ht.trans (lift.range t).1⟩,
    g.lifted_bill hq ha₀ ha hs U⟩
  intro b low high
  have lb := mul_le_mul_of_nonneg_left low p.δpos.le
  apply lifted_guard p (hl.trans low) high
  · apply max_le (mul_nonneg p.δpos.le (hl.trans low))
    linarith [hq.start_budget hd guard]
  rcases le_total d b with h | h
  · exact guard_larger guard h (by linarith)
  · intro t
    linarith [guard t,min_le_min (le_refl t) h]

/-- Comparison for the cap contract, including its deliberate forced front. -/
theorem cap_lift (g : Grid 0 p.F xs) (hq : Band p 0 d 0 s q) (hd : 0 < d)
    (hb : 0 ≤ B) (hbd : B ≤ d) (hdu : d ≤ U) (hf : U ≤ p.F)
    (he : U-d ≤ e) (he' : p.δ*B ≤ e) :
    ∃ (r : Path), Band p 0 U B 0 r ∧ bill r 0 xs ≤ bill q 0 xs + e := by
  obtain rfl := hq.immediate hd
  have he₀ := (sub_nonneg.mpr hdu).trans he
  have hs : (0:ℝ)-0 ≤ e := by linarith
  have lift := hq.toFlow.lifted le_rfl le_rfl hs hdu he (sub_nonneg.mpr hf)
  refine ⟨_,⟨lift,?_,?_⟩,g.lifted_bill hq.toFlow le_rfl le_rfl hs U⟩
  · intro b low high
    apply lifted_guard p low high (mul_nonneg p.δpos.le low)
    rcases le_total d b with h | h
    · exact guard_larger (hq.guard d hd.le le_rfl) h (by linarith)
    · exact fun t => (hq.guard b low h t).trans (le_add_of_nonneg_right he₀)
  · intro t ht
    refine le_min (ht.trans (hbd.trans hdu)) (le_min (le_max_of_le_right ?_) ?_)
    · exact (sub_zero t).ge
    · have safe := hq.guard B hb hbd B
      rw [min_self] at safe
      linarith [(hq.move _ _ ht).2]

theorem Band.front_clip (hq : Band p L U B s q) (hd : d ≤ B) :
    clip d q = full d := by
  funext t
  unfold clip full
  change min d (q t) = min d (ramp 0 t)
  rcases le_total t B with h | h
  · have eq : q t = ramp 0 t := le_antisymm
      ((hq.delay _).trans (ramp_early hq.start _))
      (max_le (hq.range t).1 (by linarith [hq.front _ h]))
    rw [eq]
  · rw [min_eq_left (hd.trans ((hq.front _ le_rfl).trans (hq.move _ _ h).1)),
      min_eq_left (show d ≤ ramp 0 t from hd.trans (h.trans (le_max_of_le_right (sub_zero t).ge)))]


end FormalResearch.Optimization.Charging
