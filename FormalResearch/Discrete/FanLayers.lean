import FormalResearch.Discrete.FanProduct

/-!
# Two simultaneous layers of cylinder caps

Condition the first layer on avoiding thin rows, then sample each
later slot independently in its own common neighborhood.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

theorem earlier_cost (A : Pattern 2 I E) (i : I) :
    paths A 1 i = if i ∈ sources (parents A) then 1 else 0 := by
  have v : i ∈ sources (parents A) ↔ ∃ e, A 1 e = i := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      obtain ⟨e,_,h⟩ := mem_row.mp hj
      exact ⟨e,h⟩
    · rintro ⟨e,h⟩
      exact mem_biUnion.mpr ⟨_,mem_univ _,mem_row.mpr ⟨e,rfl,h⟩⟩
  simp only [earlier_price,v]

theorem initial_one (A : Pattern 2 I E) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R)
    {y : V} (h : height k * Paths.density p R ≤ column p R y) (i : I) (x : V) :
    Paths.density p R ^ paths A 1 i * (initial p R (parents A) y i).p x ≤
      (if i ∈ sources (parents A) then (height k)⁻¹ else 1) * (p 1).p x := by
  rw [earlier_cost,initial]
  split
  · have g : 0 < height k := lt_of_lt_of_le (by norm_num) (height_lower k)
    have z : 0 < (p 1).mass (hit R y) := (mul_pos g hp).trans_le h
    rw [pow_one,le_inv_mul_iff₀ g]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (Law.nn _ _)).trans (by
      rw [mul_comm]
      exact restrict_bound z _)
  · simp

def redrawAt (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : I → Finset I)
    (x : I → V) (j : I) := restrictLaw (p 0) (common R (U j) x)

omit [Fintype I] [DecidableEq I] in
theorem vacant (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (x : I → V) : (p 0).mass (common R ∅ x) = 1 := by
  simp [common,Law.mass,Law.av_const]

omit [DecidableEq I] in
theorem common_pos {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) {U : I → Finset I} {x : I → V}
    (g : avoid (fails p R (cutoff d k) U) (targets U) x) (j : I) :
    0 < (p 0).mass (common R (U j) x) := by
  rcases (U j).eq_empty_or_nonempty with h|h
  · rw [h,vacant]
    norm_num
  · exact (mul_pos (cutoff_pos _ _) (pow_pos hp _)).trans_le
      (not_lt.mp (g _ (mem_filter.mpr ⟨mem_univ _,h⟩)))

theorem later_one (A : Pattern 2 I E) {p : Fin 2 → Law V}
    {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R) {x : I → V}
    (g : avoid (fails p R (cutoff d k) (parents A)) (targets (parents A)) x) (j : I) (w : V) :
    Paths.density p R ^ paths A 0 j * (redrawAt p R (parents A) x j).p w ≤
      (if j ∈ targets (parents A) then budgetLoss d k else 1) * (p 0).p w := by
  rw [later_price]
  let m := (p 0).mass (common R (parents A j) x)
  have f : (redrawAt p R (parents A) x j).p w * m ≤ (p 0).p w :=
    restrict_bound (common_pos hp g j) w
  split
  · rename_i h
    have e : cutoff d k * Paths.density p R ^ (parents A j).card ≤ m := not_lt.mp (g j h)
    have a := zero_lt_one.trans_le (budget_ge d k)
    rw [← inv_mul_le_iff₀ a,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right e (Law.nn _ _)).trans (by rw [mul_comm]; exact f)
  · rename_i h
    have z : parents A j = ∅ := by simpa [targets] using h
    have hm : m = 1 := by unfold m; rw [z,vacant]
    rw [hm,mul_one] at f
    rw [z,card_empty,pow_zero,one_mul,one_mul]
    exact f

end FormalResearch.Discrete.Paths.Fan
