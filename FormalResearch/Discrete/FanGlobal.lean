import FormalResearch.Discrete.FanLayers

/-!
# A uniform bound exponential in the number of active rows

The base is polynomial in row size and dependency degree.
It is independent of the alphabets, their laws and the density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

def feeTotal (U : I → Finset I) (d k : ℕ) :=
  ((2:ℝ)^(targets U).card * (height k)⁻¹^(sources U).card) *
    budgetLoss d k ^ (targets U).card

theorem layer_cap (A : Pattern 2 I E) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    (adj : ∀ i ∈ targets (parents A), (touches (parents A) i).card ≤ d)
    (sz : ∀ i, (parents A i).card ≤ k) :
    Atomic A p R (feeTotal (parents A) d k) := by
  let U := parents A
  obtain ⟨y,h,g⟩ := many_good hp U adj sz
  let q := block (initial p R U y)
  let B := avoid (fails p R (cutoff d k) U) (targets U)
  let μ := restrictLaw q B
  let v (x : I → V) := block (redrawAt p R U x)
  have b : 0 < q.mass B := (by positivity : 0 < (1/2:ℝ)^(targets U).card).trans_le g
  have safe (x : I → V) (x₀ : 0 < μ.p x) : B x := ((restrict_pos b x).mp x₀).2
  refine ⟨joint μ v,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,w⟩,s,rfl⟩ := (draw μ v).preimage_pos (fun z => sides z.1 z.2) z hz
    obtain ⟨x₀,w₀⟩ := draw_pos.mp s
    rw [← scan_parents]
    intro i j ij
    have e := (restrict_pos (common_pos hp (safe x x₀) j) (w j)).mp (block_support w₀ j)
    exact e.2 i ij
  have a : 1 ≤ (height k)⁻¹ := (one_le_inv₀ (lt_of_lt_of_le (by norm_num)
    (height_lower k))).mpr (by unfold height; exact sub_le_self _ (by positivity))
  have c := budget_ge d k
  apply joint_cap μ v p _ hp (pow_nonneg (zero_le_one.trans c) _)
  · intro s z
    have one := onSet_cap (p 1) (initial p R U y) (paths A 1) (sources U) hp a
      (initial_one A hp h) s z
    have red := conditional_cap q _ g (onSet s z)
    refine (mul_le_mul_of_nonneg_left red (pow_nonneg hp.le _)).trans ?_
    rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left one (by positivity)
  · intro x x₀ s z
    exact onSet_cap (p 0) (redrawAt p R U x) (paths A 0) (targets U) hp c
      (later_one A hp (safe x x₀)) s z

theorem source_count (U : I → Finset I) (sz : ∀ i, (U i).card ≤ k) :
    (sources U).card ≤ (targets U).card * k := by
  have g : sources U ⊆ (targets U).biUnion U := by
    intro x h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,x,hj⟩,hj⟩
  exact (card_le_card g).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => sz i))

theorem fee_bound (U : I → Finset I) (d : ℕ) (sz : ∀ i, (U i).card ≤ k) :
    feeTotal U d k ≤ (4 * budgetLoss d k) ^ (targets U).card := by
  have f : 0 < height k := lt_of_lt_of_le (by norm_num) (height_lower k)
  have a : 1 ≤ (height k)⁻¹ :=
    (one_le_inv₀ f).mpr (by unfold height; exact sub_le_self _ (by positivity))
  have h : (height k)⁻¹ ^ k ≤ 2 := by
    rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos f _)]
    linarith [height_power k (le_refl k)]
  let n := (targets U).card
  have e : (height k)⁻¹ ^ (sources U).card ≤ 2 ^ n := by
    refine (pow_le_pow_right₀ a (source_count U sz)).trans ?_
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  rw [feeTotal,mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity))
    (pow_nonneg (zero_le_one.trans (budget_ge d k)) _)

theorem enlarge {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {C D : ℝ}
    (h : Atomic A p R C) (le : C ≤ D) : Atomic A p R D := by
  obtain ⟨μ,a,b⟩ := h
  exact ⟨μ,a,fun T z => (b T z).trans (mul_le_mul_of_nonneg_right le (Law.mass_nonneg _ _))⟩

theorem row_upper (A : Pattern 2 I E) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    (adj : ∀ i ∈ targets (parents A), (touches (parents A) i).card ≤ d)
    (sz : ∀ i, (parents A i).card ≤ k) :
    Atomic A p R ((4 * budgetLoss d k) ^ (targets (parents A)).card) :=
  enlarge (layer_cap A hp adj sz) (fee_bound _ _ sz)

end FormalResearch.Discrete.Paths.Fan
