import FormalResearch.Optimization.ChargingLower

/-!
# A strict price of contiguous messages

Order-convex fibers suffice: labels may be permuted and chosen with knowledge
of this very tariff. The lower bound is parameterized by the length H of
both free-strip endpoints; at unit floor and α ≥ 1/2 we match it exactly.
-/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

variable {w y H ε z : ℝ} {K n : ℕ}

def Contiguous (p : Params) (f : ℝ → Fin K) : Prop :=
  ∀ a b t, Within p a → Within p b → a ≤ t → t ≤ b → f a = f b → f a = f t

def sortedCode (K : ℕ) (hk : 0 < K) (B w d : ℝ) : Fin K :=
  if h : slot B w d < K then ⟨slot B w d,h⟩ else ⟨0,hk⟩

theorem Mesh.sorted_slot (m : Mesh p (K-1) B w) (hk : 0 < K)
    (hd : d ≤ p.F) : (sortedCode K hk B w d).val = slot B w d := by
  have h := (m.slot_spec hd).2.1
  unfold sortedCode
  rw [dif_pos (by omega : slot B w d < K)]

theorem Mesh.sorted_upper (m : Mesh p (K-1) B w) (hk : 0 < K) :
    Contiguous p (sortedCode K hk B w) ∧ Guarantees p .actual w (sortedCode K hk B w) := by
  constructor
  · intro a b t ha hb low high eq
    have same := congrArg Fin.val eq
    rw [m.sorted_slot hk ha.2,m.sorted_slot hk hb.2] at same
    apply Fin.ext
    rw [m.sorted_slot hk ha.2,m.sorted_slot hk (high.trans hb.2)]
    exact le_antisymm (m.slot_mono low (high.trans hb.2))
      ((m.slot_mono high hb.2).trans same.ge)
  intro xs g
  have each (i : Fin K) := m.ordinary g (show i.val ≤ K-1 by omega)
  choose plan phys serve using each
  exact ⟨plan,phys,fun d h => serve _ d h (m.sorted_slot hk h.2).symm⟩

/-- K+1 test demands: ε and K points from B through F. -/
theorem Mesh.ordered_collision (m : Mesh p (K-1) B w) (hk : 0 < K)
    (f : ℝ → Fin K) (hf : Contiguous p f) (he : 0 < ε) (heb : ε ≤ B) :
    f ε = f B ∨ ∃ d y, Within p d ∧ Within p y ∧ B ≤ d ∧ d+w ≤ y ∧ f d = f y := by
  let point : Fin (K+1) → ℝ :=
    fun i => if i.val = 0 then ε else level B w (i.val-1)
  obtain ⟨i,j,lt,eq⟩ := finite_collision (fun i => f (point i))
  have hlt : i.val < j.val := lt
  have hj : j.val ≠ 0 := by omega
  obtain ⟨lo,up⟩ := m.level_bounds (show j.val-1 ≤ K-1 by omega)
  change f (point i) = f (point j) at eq
  unfold point at eq
  rw [if_neg hj] at eq
  by_cases z : i.val = 0
  · rw [if_pos z] at eq
    exact .inl (hf ε _ B ⟨he,heb.trans (lo.trans up)⟩ ⟨m.base.trans_le lo,up⟩ heb lo eq)
  · rw [if_neg z] at eq
    obtain ⟨lo',up'⟩ := m.level_bounds (show i.val-1 ≤ K-1 by omega)
    refine .inr ⟨_,_,⟨m.base.trans_le lo',up'⟩,⟨m.base.trans_le lo,up⟩,lo',?_,eq⟩
    rw [← level_succ]
    exact level_mono m.pos.le (by omega)

def twoStrip (p : Params) (B H : ℝ) : Tariff :=
  [(H,1),(B,0),(p.F-H,1),(p.F,0)]

structure Strips (p : Params) (B w H : ℝ) : Prop where
  wp : 0 < w
  base : 0 < B
  spend : w ≤ p.β*H
  gap : H ≤ p.δ*B
  first : w ≤ reserve p B
  space : B+H ≤ p.F

theorem Strips.hp (g : Strips p B w H) : 0 < H := by
  by_contra h
  linarith [g.wp,g.spend,mul_nonpos_of_nonneg_of_nonpos p.βpos.le (le_of_not_gt h)]

theorem Strips.width (g : Strips p B w H) : w ≤ H := by
  linarith [g.spend,mul_le_mul_of_nonneg_right p.βle g.hp.le]

theorem Strips.before (g : Strips p B w H) : H ≤ B := by
  linarith [g.gap,mul_lt_mul_of_pos_right p.δlt g.base]

theorem Strips.domain (g : Strips p B w H) : Within p B :=
  ⟨g.base,by linarith [g.space,g.hp]⟩

theorem Strips.grid (g : Strips p B w H) : Grid 0 p.F (twoStrip p B H) :=
  .cons g.hp.le zero_le_one le_rfl (.cons g.before le_rfl zero_le_one
    (.cons (by linarith [g.space]) zero_le_one le_rfl
      (.cons (by linarith [g.hp]) le_rfl zero_le_one (.nil _))))

theorem strip_bill (h : q 0 = 0) :
    bill q 0 (twoStrip p B H) = q H + (q (p.F-H) - q B) := by
  simp [twoStrip,bill,h]

theorem Strips.exact (g : Strips p B w H) (lo : B ≤ d) (hd : d ≤ p.F) :
    ∃ r, Allowed p .actual d r ∧ Physical p r ∧ bill r 0 (twoStrip p B H) = d-B := by
  let a := min H (p.F-d)
  have hs : 0 ≤ a := le_min g.hp.le (sub_nonneg.mpr hd)
  have hsH : a ≤ H := min_le_left _ _
  have hf : a ≤ p.F-d := min_le_right _ _
  have room : B+H-d ≤ a :=
    le_min (by linarith) (by linarith [g.space])
  have hg := g.gap.trans (mul_le_mul_of_nonneg_left lo p.δpos.le)
  have hdh := g.before.trans lo
  have comp := twoLeg_allowed .actual hs hf g.hp.le hdh hg (hsH.trans hg)
  refine ⟨_,comp,twoLeg_physical _ _ _ _,?_⟩
  obtain ⟨_,data⟩ := comp
  rw [strip_bill data.toFlow.zero,twoLeg_tail hf g.hp.le hdh,
    twoLeg_early hf hsH (by linarith [g.before] : H-a ≤ d-H),
    twoLeg_early hf (hsH.trans g.before) (by linarith : B-a ≤ d-H)]
  linarith

theorem Strips.large_pair (g : Strips p B w H)
    (small : Allowed p .actual d (clip d q)) (large : Allowed p .actual y (clip y q))
    (gap : d+w ≤ y) :
    d-B+w ≤ bill (clip d q) 0 (twoStrip p B H) := by
  obtain ⟨_,data⟩ := small
  obtain ⟨_,other⟩ := large
  have high := (other.move (p.F-H) p.F (by linarith [g.hp])).2
  rw [other.finish] at high
  have delivered : d+w-H ≤ clip d q (p.F-H) := by
    refine le_min (by linarith [g.width]) ?_
    have h : clip y q (p.F-H) ≤ q (p.F-H) := min_le_right _ _
    linarith
  rw [strip_bill data.toFlow.zero]
  linarith [(data.move _ _ g.before).2]

theorem Strips.low_pair (g : Strips p B w H) (he : 0 < ε) (heb : ε ≤ B)
    (small : Allowed p .actual ε (clip ε q)) (base : Allowed p .actual B (clip B q)) :
    w - p.β*(p.δ*ε) ≤ bill (clip B q) 0 (twoStrip p B H) := by
  obtain ⟨_,tiny⟩ := small
  obtain ⟨s,data⟩ := base
  have guard : Guard p ε (clip ε (clip B q)) := by
    have cl : clip ε (clip B q) = clip ε q := by
      funext t
      simp only [clip,← min_assoc,min_eq_left heb]
    rw [cl]
    exact tiny.guard ε le_rfl le_rfl
  have start := (data.toFlow.clipped he.le heb).start_budget he guard
  have early := data.ready 0 H g.hp.le
  rw [data.toFlow.zero,ramp_zero data.start,sub_zero,zero_add] at early
  have paid : w - p.β*(p.δ*ε) ≤ clip B q H := by
    apply le_trans _ early
    refine le_min ?_ ?_
    · exact (sub_le_self _ (mul_nonneg p.βpos.le (mul_nonneg p.δpos.le he.le))).trans g.first
    · have h : H-p.δ*ε ≤ ramp s H := le_max_of_le_right (by linarith)
      linarith [g.spend,mul_le_mul_of_nonneg_left h p.βpos.le]
  rw [strip_bill data.toFlow.zero]
  linarith [(data.move B (p.F-H) (by linarith [g.space])).1]


/-- The tariff is fixed even while ε varies. This proves a supremum lower
bound without inserting d=0 into the domain. -/
theorem Strips.obstruction (g : Strips p B w H) (m : Mesh p (K-1) B w)
    (hk : 0 < K) (f : ℝ → Fin K) (hf : Contiguous p f) (plan : Fin K → Path)
    (hz : z < w) : Defeats p .actual (twoStrip p B H) z f plan := by
  intro serve
  let ε := min B (w-z)
  have he : 0 < ε := lt_min g.base (sub_pos.mpr hz)
  have heb : ε ≤ B := min_le_left _ _
  rcases m.ordered_collision hk f hf he heb with low | ⟨d,y,hd,hy,lo,gap,eq⟩
  · have tiny := serve ε ⟨he,heb.trans g.domain.2⟩
    rw [low] at tiny
    have pay := g.low_pair he heb tiny (serve B g.domain)
    obtain ⟨r,safe,phys,cheap⟩ := g.exact le_rfl g.domain.2
    refine ⟨_,g.domain,r,safe,phys,?_⟩
    have elim : p.β*(p.δ*ε) ≤ w-z := by
      have de : p.δ*ε ≤ ε := by linarith [mul_le_mul_of_nonneg_right p.δlt.le he.le]
      have h := mul_le_mul_of_nonneg_right p.βle (mul_nonneg p.δpos.le he.le)
      exact le_trans (by linarith : p.β*(p.δ*ε) ≤ ε) (min_le_right _ _)
    linarith
  · have large := serve y hy
    rw [← eq] at large
    have pay := g.large_pair (serve d hd) large gap
    obtain ⟨r,safe,phys,cheap⟩ := g.exact lo hd.2
    exact ⟨_,hd,r,safe,phys,by linarith⟩

theorem Mesh.on_off_strips (m : Mesh p (K-1) B w) (hk : 2 ≤ K)
    (hβ : p.β = 1) (hα : p.δ ≤ 1/2) : Strips p B w w := by
  refine ⟨m.pos,m.base,by rw [hβ,one_mul],m.scale.ge,?_,?_⟩
  · unfold reserve
    linarith [m.scale,mul_le_mul_of_nonneg_right hα m.base.le]
  · have h := (m.level_bounds (show 0+1 ≤ K-1 by omega)).2
    rwa [level_succ,level_zero] at h

/-- Exact optimum with contiguous messages, comparing even price-aware
intervals to a construction fixed before prices. -/
theorem sorted_minimax (p : Params) (hk : 2 ≤ K) (hβ : p.β = 1) (hα : p.δ ≤ 1/2) :
    (∃ f : ℝ → Fin K, Contiguous p f ∧ Guarantees p .actual (value p (K-1)) f) ∧
    ∃ xs, Grid 0 p.F xs ∧ ∀ (f : ℝ → Fin K), Contiguous p f →
      ∀ (plan : Fin K → Path) (z : ℝ), z < value p (K-1) → Defeats p .actual xs z f plan := by
  have m := standard_mesh p (K-1)
  have g := m.on_off_strips hk hβ hα
  exact ⟨⟨_,m.sorted_upper (by omega)⟩,_,g.grid,
    fun f hf plan _ hz => g.obstruction m (by omega) f hf plan hz⟩

theorem ordered_strict (p : Params) (hk : 2 ≤ K) :
    value p K < value p (K-1) := by
  apply div_lt_div_of_pos_left p.pos
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos zero_lt_one p.δpos)
  · exact add_lt_add_left (Nat.cast_lt.mpr (by omega)) _

theorem two_symbol_values (p : Params) (h : p.δ = 1/4) :
    value p 2 = p.F/6 ∧ value p (2-1) = p.F/5 := by
  unfold value
  rw [h]
  norm_num


end FormalResearch.Optimization.Charging
