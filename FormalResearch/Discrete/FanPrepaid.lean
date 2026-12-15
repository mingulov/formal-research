import FormalResearch.Discrete.FanTwoOffer

/-!
# A cone of simultaneous offers

Keep one matrix with its row totals and every restricted cylinder.
Zero rows, sums and nonnegative multiples are handled before normalization.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


def rawPin (u : (I → V) → ℝ) (S : Finset I) (x : I → V) :=
  ∑ z, u z * (if onSet S x z then 1 else 0)

def Prepaid (β : Law V) (G : V → V → Prop) (J : Finset I)
    (P W : ℝ) (α : V → ℝ) :=
  ∃ m : V → (I → V) → ℝ,
    (∀ v x, 0 ≤ m v x) ∧ (∀ v x, 0 < m v x → ∀ i ∈ J, G v (x i)) ∧
    W * (∑ v, α v) ≤ ∑ v, ∑ x, m v x ∧
    ∀ S ⊆ J, ∀ x, P^S.card * (∑ v, rawPin (m v) S x) ≤ (∑ v, α v)*leafPrior β S x ∧
      ∀ v, P^(S.card+1)*rawPin (m v) S x ≤ α v * leafPrior β S x

theorem prepaid_zero (β : Law V) (G : V → V → Prop) (J : Finset I)
    (P W : ℝ) : Prepaid β G J P W 0 := by
  refine ⟨fun _ _ => 0,?_⟩
  simp [rawPin]

theorem prepaid_add (h : Prepaid β G J P W α) (g : Prepaid β G J P W δ) :
    Prepaid β G J P W (α+δ) := by
  obtain ⟨m,n,r,w,b⟩ := h
  obtain ⟨m',n',r',w',b'⟩ := g
  refine ⟨m+m',fun v x => add_nonneg (n v x) (n' v x),?_,?_,?_⟩
  · intro v x z
    rcases lt_or_ge 0 (m v x) with t|t
    · exact r _ _ t
    · exact r' _ _ (by simp only [Pi.add_apply] at z; linarith)
  · simp only [Pi.add_apply,sum_add_distrib,mul_add]
    exact add_le_add w w'
  intro S hs x
  have e (v) : rawPin (m v+m' v) S x = rawPin (m v) S x + rawPin (m' v) S x := by
    simp only [rawPin,Pi.add_apply,add_mul,sum_add_distrib]
  simp only [e,Pi.add_apply,sum_add_distrib,mul_add,add_mul]
  exact ⟨add_le_add (b S hs x).1 (b' S hs x).1,
    fun v => add_le_add ((b S hs x).2 v) ((b' S hs x).2 v)⟩

theorem prepaid_smul (t : 0 ≤ a) (h : Prepaid β G J P W α) :
    Prepaid β G J P W (a • α) := by
  obtain ⟨m,n,r,w,b⟩ := h
  refine ⟨a • m,fun v x => mul_nonneg t (n v x),?_,?_,?_⟩
  · intro v x z
    exact r _ _ (pos_of_mul_pos_right z t)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left w t
  intro S hs x
  have e (v) : rawPin (a • m v) S x = a * rawPin (m v) S x := by
    simp only [rawPin,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  simp only [e,Pi.smul_apply,smul_eq_mul,← mul_sum]
  constructor
  · rw [mul_left_comm,mul_assoc a]
    exact mul_le_mul_of_nonneg_left (b S hs x).1 t
  intro v
  rw [mul_left_comm,mul_assoc a]
  exact mul_le_mul_of_nonneg_left ((b S hs x).2 v) t

theorem prepaid_sum {Z : Type} [Fintype Z] (f : Z → V → ℝ)
    (h : ∀ i, Prepaid β G J P W (f i)) : Prepaid β G J P W (∑ i, f i) := by
  suffices ∀ s : Finset Z, Prepaid β G J P W (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact prepaid_zero _ _ _ _ _
  | @insert i s g ih => rw [sum_insert g]; exact prepaid_add (h i) ih
end FormalResearch.Discrete.Paths.Fan
