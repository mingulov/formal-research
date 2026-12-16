import FormalResearch.Discrete.FanOverlapFamily

/-!
# The strict base-two threshold for a single fork
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- With one common parent the critical base is 2, and it is excluded. -/
theorem overlap_one (w : 0 < δ) (l : δ < 1) :
    overlapGauge δ K 1 a b ↔ (b:ℝ) ≤ K * (2-δ)^(a-1) := by
  have d : 0 < 2-δ := by linarith
  have g : (b:ℝ)*(2-δ)⁻¹ ^ (a-1) ≤ K ↔ (b:ℝ) ≤ K * (2-δ)^(a-1) := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos d _)]
  constructor
  · rintro ⟨x,Q,_,_,v,e,h⟩
    rw [pow_one] at v
    subst x
    have t : Q = (2-δ)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff d.ne').mpr e
    exact g.mp (by simpa [t] using h)
  intro h
  exact ⟨δ,(2-δ)⁻¹,w,l,pow_one _,inv_mul_cancel₀ d.ne',by simpa only [Nat.cast_one,mul_one] using g.mpr h⟩

theorem overlap_in_forks (A : Pattern 2 I E) (r : i ≠ j) :
    parents A i ∩ parents A j ⊆ forks A := by
  intro x h
  obtain ⟨u,v⟩ := mem_inter.mp h
  exact mem_filter.mpr ⟨mem_univ _,one_lt_card.mpr ⟨i,(child_iff A x i).2 u,
    j,(child_iff A x j).2 v,r⟩⟩

def overlapExponential (A : Pattern 2 I E) (r K : ℝ) :=
  ∀ i j, i ≠ j → 1 ≤ (parents A i ∩ parents A j).card →
    (parents A i).card ≤ (parents A j).card →
    ((parents A j).card : ℝ) ≤ K * r^((parents A i).card-1)

theorem overlap_one_iff (v : (forks A).card ≤ 1) (w : 0 < δ) (l : δ < 1) :
    overlapPairs A δ K ↔ overlapExponential A (2-δ) K := by
  have m (i j : I) (n : i ≠ j) (h : 1 ≤ (parents A i ∩ parents A j).card) :
      (parents A i ∩ parents A j).card = 1 :=
    le_antisymm ((card_le_card (overlap_in_forks A n)).trans v) h
  constructor
  · intro u i j n h s
    have z := u i j n h s
    rw [m i j n h] at z
    exact (overlap_one w l).mp z
  intro u i j n h s
  rw [m i j n h]
  exact (overlap_one w l).mpr (u i j n h s)

theorem single_fork_iff (F : Family)
    (h : ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → (core A).card ≤ 2 ∧ (forks A).card ≤ 1) :
    UniformFamily F ↔ ∃ r K : ℝ, 1 < r ∧ r < 2 ∧ 1 ≤ K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
        F A → overlapExponential A r K := by
  rw [overlap_iff F (fun A a => (h A a).1)]
  constructor
  · rintro ⟨δ,K,w,l,c,g⟩
    refine ⟨2-δ,K,by linarith,by linarith,c,?_⟩
    intro I E _ _ A a
    exact (overlap_one_iff (h A a).2 w l).mp (g A a)
  rintro ⟨r,K,w,l,c,g⟩
  have n : 0 < 2-r := by linarith
  have t : 2-r < 1 := by linarith
  refine ⟨2-r,K,n,t,c,?_⟩
  intro I E _ _ A a
  apply (overlap_one_iff (h A a).2 n t).mpr
  rw [sub_sub_cancel]
  exact g A a

end FormalResearch.Discrete.Paths.Fan
