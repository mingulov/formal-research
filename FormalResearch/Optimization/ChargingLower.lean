import FormalResearch.Optimization.ChargingMesh
import Mathlib.Data.Fintype.Pigeonhole

/-! Sharp lower bound. One final free interval suffices; no ordering or
tariff-independence assumption on the message map, and no demand floor. -/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

variable {w y : ℝ} {K n i j : ℕ} {c : Contract}

/-- A physical comparator: first d-w starting at s, then finish at the end. -/
def twoLeg (p : Params) (d w s : ℝ) : Path :=
  fun t => max (clip (d-w) (ramp s) t) (clip d (ramp (p.F-d)) t)

theorem twoLeg_physical (p : Params) (d w s : ℝ) : Physical p (twoLeg p d w s) :=
  ((Physical.ramp p s).clip _).max ((Physical.ramp p _).clip _)

theorem twoLeg_delay (hf : s ≤ p.F-d) (w t : ℝ) :
    twoLeg p d w s t ≤ ramp s t :=
  max_le (min_le_right _ _) ((min_le_right _ _).trans (ramp_early hf _))

theorem twoLeg_early (hf : s ≤ p.F-d) (hs : s ≤ t) (he : t-s ≤ d-w) :
    twoLeg p d w s t = t-s := by
  apply le_antisymm ((twoLeg_delay hf w t).trans (ramp_eq hs).le)
  exact le_max_of_le_left (le_min he (ramp_eq hs).ge)

theorem twoLeg_tail (hf : s ≤ p.F-d) (hw : 0 ≤ w) (hd : w ≤ d) :
    twoLeg p d w s (p.F-w) = d-w := by
  unfold twoLeg clip
  rw [ramp_eq (by linarith : s ≤ p.F-w),ramp_eq (by linarith : p.F-d ≤ p.F-w),
    min_eq_left (by linarith : d-w ≤ p.F-w-s),
    min_eq_right (by linarith : p.F-w-(p.F-d) ≤ d)]
  exact max_eq_left (by linarith)

theorem twoLeg_flow (p : Params) (hs : 0 ≤ s) (hf : s ≤ p.F-d)
    (hw : 0 ≤ w) (hd : w ≤ d) (hg : w ≤ p.δ*d) :
    Flow p d s (twoLeg p d w s) := by
  have hd₀ := hw.trans hd
  refine ⟨hs,by linarith,?_,?_,twoLeg_delay hf w,
    ((Moves.const _).min (ramp_moves _)).max ((Moves.const _).min (ramp_moves _)),?_⟩
  · unfold twoLeg clip
    rw [ramp_eq (by linarith : p.F-d ≤ p.F),sub_sub_cancel,min_self]
    exact max_eq_right ((min_le_left _ _).trans (by linarith))
  · intro t
    exact ⟨le_max_of_le_left (le_min (sub_nonneg.mpr hd) (ramp_nonneg _ _)),
      max_le ((min_le_left _ _).trans (by linarith)) (min_le_left _ _)⟩
  · intro a b hab
    apply le_max_of_le_left
    apply le_min
    · apply (min_le_left _ _).trans
      unfold reserve
      linarith
    · exact (min_le_min le_rfl (add_le_add_left (twoLeg_delay hf w a) _)).trans
        (Ready.ramp p _ s _ _ hab)

theorem twoLeg_allowed (c : Contract) (hs : 0 ≤ s) (hf : s ≤ p.F-d)
    (hw : 0 ≤ w) (hd : w ≤ d) (hg : w ≤ p.δ*d) (hstart : s ≤ p.δ * lower c d) :
    Allowed p c d (twoLeg p d w s) := by
  have flow := twoLeg_flow p hs hf hw hd hg
  refine ⟨s,flow,?_,fun t ht => ht.trans (flow.range _).1⟩
  intro b low high t
  apply le_max_of_le_left
  apply le_min
  · have h := reserve_mono p high
    unfold reserve at h
    linarith [min_le_right t b]
  · apply le_max_of_le_right
    linarith [min_le_left t b,mul_le_mul_of_nonneg_left low p.δpos.le]

/-- A shared larger demand y forces completion of the smaller d by F-w. -/
theorem finish_by_strip (large : Allowed p c y (clip y q)) (gap : d+w ≤ y)
    (hw : 0 ≤ w) : clip d q (p.F-w) = d := by
  obtain ⟨s,h⟩ := large
  have deadline := (h.move (p.F-w) p.F (by linarith)).2
  rw [h.finish] at deadline
  have lo : d ≤ clip y q (p.F-w) := by linarith
  exact min_eq_left (lo.trans (min_le_right _ _))

def lastFree (p : Params) (w : ℝ) : Tariff := [(p.F-w,1),(p.F,0)]

theorem lastFree_grid (p : Params) (hw : 0 ≤ w) (hf : w ≤ p.F) :
    Grid 0 p.F (lastFree p w) :=
  .cons (sub_nonneg.mpr hf) zero_le_one le_rfl
    (.cons (by linarith) le_rfl zero_le_one (.nil _))

theorem lastFree_bill (z : q 0 = 0) : bill q 0 (lastFree p w) = q (p.F-w) := by
  simp [lastFree,bill,z]

theorem finite_collision (f : Fin (K+1) → Fin K) :
    ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i,j,h,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne h with g | g
  · exact ⟨i,j,g,eq⟩
  · exact ⟨j,i,g,eq.symm⟩

theorem Mesh.collision (m : Mesh p K B w) (encode : ℝ → Fin K) :
    ∃ d y, Within p d ∧ Within p y ∧ B ≤ d ∧ d+w ≤ y ∧ encode d = encode y := by
  obtain ⟨i,j,lt,eq⟩ := finite_collision (fun i => encode (level B w i.val))
  obtain ⟨lo,up⟩ := m.level_bounds (Nat.le_of_lt_succ i.isLt)
  obtain ⟨lo',up'⟩ := m.level_bounds (Nat.le_of_lt_succ j.isLt)
  refine ⟨_,_,⟨m.base.trans_le lo,up⟩,⟨m.base.trans_le lo',up'⟩,lo,?_,eq⟩
  rw [← level_succ]
  exact level_mono m.pos.le (show i.val+1 ≤ j.val from lt)

theorem Mesh.lower_bound (m : Mesh p K B w) (c : Contract)
    (encode : ℝ → Fin K) (plan : Fin K → Path) :
    Defeats p c (lastFree p w) w encode plan := by
  intro serves
  obtain ⟨d,y,h,h',lo,gap,eq⟩ := m.collision encode
  have safe := serves y h'
  rw [← eq] at safe
  have early := finish_by_strip safe gap m.pos.le
  have hs : 0 ≤ p.F-d := sub_nonneg.mpr h.2
  have hd := m.wide.le.trans lo
  have res := m.scale.ge.trans (mul_le_mul_of_nonneg_left lo p.δpos.le)
  have comp := twoLeg_allowed c (le_refl 0) hs m.pos.le hd res
    (mul_nonneg p.δpos.le (lower_bounds c h.1.le).1)
  refine ⟨d,h,_,comp,twoLeg_physical _ _ _ _,?_⟩
  obtain ⟨_,small⟩ := serves d h
  obtain ⟨_,q⟩ := comp
  rw [lastFree_bill q.toFlow.zero,lastFree_bill small.toFlow.zero,
    early,twoLeg_tail hs m.pos.le hd]
  linarith

/-- Sharp normalized minimax excess bill in both contracts. Upper: fixed
code before prices; physical trajectories against all relaxed comparators.
Lower: one price path even for price-aware encoders and relaxed controllers;
an explicit physical comparator certifies the excess. -/
theorem charging_minimax (p : Params) (c : Contract) (hk : 0 < K) :
    (∃ encode : ℝ → Fin K, Guarantees p c (value p K) encode) ∧
    ∃ xs, Grid 0 p.F xs ∧ ∀ (encode : ℝ → Fin K) (plan : Fin K → Path),
      Defeats p c xs (value p K) encode plan := by
  have m := standard_mesh p K
  constructor
  · cases c with
    | actual => exact ⟨_,m.tail_upper hk⟩
    | cap => exact ⟨_,m.cap_upper hk⟩
  · exact ⟨_,lastFree_grid p m.pos.le (m.wide.le.trans
      ((m.level_bounds (le_refl K)).1.trans m.top.le)),m.lower_bound c⟩


/-- The advertised tail code really is noncontiguous at every K ≥ 2. -/
theorem Mesh.tail_disconnected (m : Mesh p K B w) (hk : 2 ≤ K) :
    ∃ d, B < d ∧ d < p.F ∧
      let code := tailCode K (by omega) p B w
      code B = code p.F ∧ code d ≠ code B := by
  have two : level B w (1+1) ≤ p.F := (m.level_bounds hk).2
  rw [level_succ,show (1:ℕ) = 0+1 from rfl,level_succ,level_zero] at two
  let d := B+w/2
  have ld : B < d := by dsimp [d]; linarith [m.pos]
  have ud : d < p.F-w := by dsimp [d]; linarith [m.pos]
  have ud' : d < p.F := by linarith [m.pos]
  have pos : 0 < K := by omega
  have same := (m.tail_exact pos (ld.trans ud').le).mpr (.inl le_rfl)
  have last := (m.tail_exact pos le_rfl).mpr (.inr (by linarith [m.pos]))
  refine ⟨d,ld,ud',Fin.ext (same.trans last.symm),?_⟩
  intro eq
  have z := (m.tail_exact pos ud'.le).mp ((congrArg Fin.val eq).trans same)
  exact z.elim (not_le_of_gt ld) (not_le_of_gt ud)

/-- Even this easier formulation (price-aware, physical competitors only,
controller allowed the relaxed constraints) cannot beat the same value. -/
def Possible (p : Params) (c : Contract) (K : ℕ) (z : ℝ) : Prop :=
  ∀ xs, Grid 0 p.F xs → ∃ (encode : ℝ → Fin K) (plan : Fin K → Path),
    ∀ d, Within p d → Allowed p c d (clip d (plan (encode d))) ∧
      ∀ q, Allowed p c d q → Physical p q →
        bill (clip d (plan (encode d))) 0 xs ≤ bill q 0 xs + z

theorem possible_iff (p : Params) (c : Contract) (hk : 0 < K) (z : ℝ) :
    Possible p c K z ↔ p.F / ((K:ℝ) + 1/p.δ) ≤ z := by
  obtain ⟨⟨code,upper⟩,xs,g,lb⟩ := charging_minimax p c hk
  constructor
  · intro test
    obtain ⟨f,plan,serve⟩ := test xs g
    obtain ⟨d,h,q,safe,phys,loss⟩ := lb f plan (fun d hd => (serve d hd).1)
    exact le_of_add_le_add_left (loss.trans ((serve d h).2 q safe phys))
  · intro h xs' g'
    obtain ⟨plan,_,serve⟩ := upper xs' g'
    refine ⟨code,plan,?_⟩
    intro d hd
    exact ⟨(serve d hd).1,fun q hq _ => ((serve d hd).2 q hq).trans (add_le_add_right h _)⟩


end FormalResearch.Optimization.Charging
