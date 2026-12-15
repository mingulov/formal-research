import FormalResearch.Optimization.ChargingModel

/-! Exact class geometry. The message is fixed before the tariff is known. -/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

variable {w : ℝ} {K n i j : ℕ}

def value (p : Params) (n : ℕ) := p.F / ((n:ℝ) + 1/p.δ)

structure Mesh (p : Params) (n : ℕ) (B w : ℝ) : Prop where
  pos : 0 < w
  base : 0 < B
  scale : p.δ * B = w
  total : B + (n:ℝ)*w = p.F

theorem standard_mesh (p : Params) (n : ℕ) :
    Mesh p n (value p n / p.δ) (value p n) := by
  have den := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n)
    (div_pos zero_lt_one p.δpos)
  have w : 0 < value p n := div_pos p.pos den
  refine ⟨w,div_pos w p.δpos,mul_div_cancel₀ _ p.δpos.ne',?_⟩
  have total : value p n * ((n:ℝ) + 1/p.δ) = p.F := div_mul_cancel₀ _ den.ne'
  rw [one_div] at total
  rw [div_eq_mul_inv]
  linarith

def level (B w : ℝ) (i : ℕ) := B + (i:ℝ)*w

theorem level_zero (B w : ℝ) : level B w 0 = B := by simp [level]

theorem level_succ (B w : ℝ) (i : ℕ) : level B w (i+1) = level B w i + w := by
  simp only [level,Nat.cast_succ]
  linarith

theorem level_mono (hw : 0 ≤ w) (h : i ≤ j) : level B w i ≤ level B w j :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hw) _

theorem Mesh.top (m : Mesh p n B w) : level B w n = p.F := m.total

theorem Mesh.wide (m : Mesh p n B w) : w < B := by
  linarith [m.scale,mul_lt_mul_of_pos_right p.δlt m.base]

theorem Mesh.level_bounds (m : Mesh p n B w) (h : i ≤ n) :
    B ≤ level B w i ∧ level B w i ≤ p.F := by
  constructor
  · exact (level_zero B w).symm.le.trans (level_mono m.pos.le (Nat.zero_le i))
  · exact (level_mono m.pos.le h).trans m.top.le

/-- Least upper grid index, defined arbitrarily outside the demand domain. -/
def slot (B w d : ℝ) : ℕ := by
  classical
  exact if h : ∃ j, d ≤ level B w j then Nat.find h else 0

theorem Mesh.slot_spec (m : Mesh p n B w) (hd : d ≤ p.F) :
    d ≤ level B w (slot B w d) ∧ slot B w d ≤ n ∧
    ∀ j, d ≤ level B w j → slot B w d ≤ j := by
  classical
  have h : d ≤ level B w n := hd.trans m.top.ge
  have ex : ∃ j, d ≤ level B w j := ⟨_,h⟩
  unfold slot
  rw [dif_pos ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex h,fun _ h' => Nat.find_min' ex h'⟩

theorem Mesh.slot_mono (m : Mesh p n B w) (h : a ≤ b) (hb : b ≤ p.F) :
    slot B w a ≤ slot B w b :=
  (m.slot_spec (h.trans hb)).2.2 _ (h.trans (m.slot_spec hb).1)

theorem Mesh.slot_zero (m : Mesh p n B w) (hd : d ≤ p.F) :
    slot B w d = 0 ↔ d ≤ B := by
  have g := m.slot_spec hd
  constructor
  · intro h
    simpa [h,level_zero] using g.1
  · exact fun k => Nat.eq_zero_of_le_zero (g.2.2 0 (k.trans (level_zero B w).ge))

theorem Mesh.slot_room (m : Mesh p n B w) (hd : d ≤ p.F)
    (h : slot B w d ≠ 0) : level B w (slot B w d) - w < d := by
  have spec := m.slot_spec hd
  generalize he : slot B w d = i at *
  cases i with
  | zero => contradiction
  | succ i =>
    have gap : level B w i < d :=
      lt_of_not_ge (fun g => Nat.not_succ_le_self i (spec.2.2 _ g))
    rw [level_succ]
    linarith

/-- Plan for an ordinary slot, indexed by its upper endpoint. -/
theorem Mesh.ordinary (m : Mesh p n B w) (g : Grid 0 p.F xs) (hi : i ≤ n) :
    ∃ q, Physical p q ∧ ∀ d, Within p d → slot B w d = i →
        Meets p .actual xs w d q := by
  by_cases z : i = 0
  · refine ⟨_,Physical.full p p.F,?_⟩
    intro d h eq
    exact extreme_policy g .actual h (.inl
      ((mul_le_mul_of_nonneg_left ((m.slot_zero h.2).mp (eq.trans z)) p.δpos.le).trans m.scale.le))
  obtain ⟨lo,up⟩ := m.level_bounds hi
  obtain ⟨q,phys,serve⟩ := middle_policy g
    (show 0 ≤ level B w i-w by linarith [m.wide])
    (show level B w i-w ≤ level B w i by linarith [m.pos]) up
    (show level B w i-(level B w i-w) ≤ w by linarith)
  refine ⟨q,phys,?_⟩
  intro d h eq
  subst i
  exact serve d h (m.slot_room h.2 z).le (m.slot_spec h.2).1

/-- Nonmonotone true-demand code. Both tails, including endpoints, have
label zero. Each remaining demand uses its positive ordinary slot. -/
def tailCode (K : ℕ) (hk : 0 < K) (p : Params) (B w d : ℝ) : Fin K :=
  if d ≤ B ∨ p.F-w ≤ d then ⟨0,hk⟩
  else if h : slot B w d < K then ⟨slot B w d,h⟩ else ⟨0,hk⟩

theorem Mesh.inner (m : Mesh p K B w) (hd : d ≤ p.F)
    (h : ¬(d ≤ B ∨ p.F-w ≤ d)) : 0 < slot B w d ∧ slot B w d < K := by
  have nz : slot B w d ≠ 0 := fun q => h (.inl ((m.slot_zero hd).mp q))
  refine ⟨Nat.pos_of_ne_zero nz,lt_of_le_of_ne (m.slot_spec hd).2.1 ?_⟩
  intro eq
  have room := m.slot_room hd nz
  rw [eq,m.top] at room
  exact h (.inr room.le)

theorem Mesh.tail_exact (m : Mesh p K B w) (hk : 0 < K) (hd : d ≤ p.F) :
    (tailCode K hk p B w d).val = 0 ↔ d ≤ B ∨ p.F-w ≤ d := by
  unfold tailCode
  by_cases h : d ≤ B ∨ p.F-w ≤ d
  · rw [if_pos h]; exact iff_of_true rfl h
  · obtain ⟨nz,lt⟩ := m.inner hd h
    rw [if_neg h,dif_pos lt]
    exact iff_of_false (Nat.ne_of_gt nz) h

theorem Mesh.tail_upper (m : Mesh p K B w) (hk : 0 < K) :
    Guarantees p .actual w (tailCode K hk p B w) := by
  intro xs g
  have each (i : Fin K) : ∃ q, Physical p q ∧
      ∀ d, Within p d → tailCode K hk p B w d = i → Meets p .actual xs w d q := by
    by_cases z : i.val = 0
    · refine ⟨_,Physical.full p p.F,?_⟩
      intro d h eq
      have tail := (m.tail_exact hk h.2).mp (by rw [eq,z])
      exact extreme_policy g .actual h (tail.imp_left
        (fun hd => (mul_le_mul_of_nonneg_left hd p.δpos.le).trans m.scale.le))
    obtain ⟨q,phys,serve⟩ := m.ordinary g i.isLt.le
    refine ⟨q,phys,?_⟩
    intro d h eq
    have inner : ¬(d ≤ B ∨ p.F-w ≤ d) := fun t => z
      (by rw [← eq]; exact (m.tail_exact hk h.2).mpr t)
    apply serve d h
    rw [← eq,tailCode,if_neg inner,dif_pos (m.inner h.2 inner).2]
  choose plan phys serve using each
  exact ⟨plan,phys,fun d h => serve _ d h rfl⟩

/-- Cap code merges the base with the first interval rather than the last. -/
def capCode (K : ℕ) (hk : 0 < K) (B w d : ℝ) : Fin K :=
  if h : slot B w d - 1 < K then ⟨slot B w d - 1,h⟩ else ⟨0,hk⟩

theorem Mesh.cap_upper (m : Mesh p K B w) (hk : 0 < K) :
    Guarantees p .cap w (capCode K hk B w) := by
  intro xs g
  have each (i : Fin K) : ∃ q, Physical p q ∧
      ∀ d, Within p d → capCode K hk B w d = i → Meets p .cap xs w d q := by
    obtain ⟨lo,up⟩ := m.level_bounds (i := i.val+1) i.isLt
    obtain ⟨q,phys,serve⟩ := cap_policy g m.base.le lo up m.scale.le
    refine ⟨q,phys,?_⟩
    intro d h eq
    obtain ⟨high,le,_⟩ := m.slot_spec h.2
    have lt : slot B w d - 1 < K := by omega
    have idx : i.val = slot B w d - 1 := by rw [← eq,capCode,dif_pos lt]
    apply serve d h
    · exact high.trans (level_mono m.pos.le (by omega))
    · by_cases z : slot B w d = 0
      · exact .inl ((m.slot_zero h.2).mp z)
      have room := m.slot_room h.2 z
      rw [show i.val+1 = slot B w d by omega]
      right
      linarith
  choose plan phys serve using each
  exact ⟨plan,phys,fun d h => serve _ d h rfl⟩


end FormalResearch.Optimization.Charging
