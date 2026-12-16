import FormalResearch.Discrete.FanResponsePivot

/-!
# Cost of a single interpolation step

Choosing the pivot row after the direction controls the
amplification without any lower bound on a determinant.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {F₀ : (X → ℝ) → Prop} {V₀ : Finset X} {Q₀ : Finset (X → ℝ)}
variable {u₀ v₀ w₀ f₀ : X → ℝ} {a₀ b₀ : ℝ}


def nextCost (a b C : ℝ) := ((a+b)*C+1)/a

theorem pivot_bound (ha : 0 < a) (hb : 0 ≤ b) (lc : 0 ≤ L)
    (h : a * scoreSize w₀ ≤ |readout w₀ f₀|) (t : readout w₀ f₀ ≠ 0)
    (k : |readout u₀ f₀| ≤ b * scoreSize u₀)
    (q : scoreSize u₀ ≤ L*measurements Q₀ v₀) (e : f₀ ∉ Q₀) :
    let x := (readout v₀ f₀ - readout u₀ f₀) / readout w₀ f₀
    scoreSize (u₀+x • w₀) ≤ nextCost a b L * measurements (insert f₀ Q₀) v₀ := by
  intro x
  have v : |x| * |readout w₀ f₀| = |readout v₀ f₀ - readout u₀ f₀| := by
    rw [← abs_mul]
    unfold x
    rw [div_mul_cancel₀ _ t]
  have z := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  rw [v] at z
  have o := z.trans ((abs_sub _ _).trans (add_le_add le_rfl k))
  have g := scoreSize_add u₀ (x • w₀)
  rw [scoreSize_smul] at g
  have j := mul_le_mul_of_nonneg_left g ha.le
  have r := mul_le_mul_of_nonneg_left q (add_nonneg ha.le hb)
  have f : measurements (insert f₀ Q₀) v₀ = |readout v₀ f₀| + measurements Q₀ v₀ :=
    sum_insert e
  rw [f,nextCost,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [o,j,r,measurements_nn Q₀ v₀,
    mul_nonneg (mul_nonneg (add_nonneg ha.le hb) lc) (abs_nonneg (readout v₀ f₀))]

theorem pivot_interpolates {i : X} (ha : 0 < a) (hb : 0 ≤ b) (lc : 0 ≤ L)
    (h : a * scoreSize w₀ ≤ |readout w₀ f₀|) (t : readout w₀ f₀ ≠ 0)
    (g : OnCoords (insert i V₀) w₀) (k : ∀ r ∈ Q₀, readout w₀ r = 0)
    (u : ∀ v, |readout v f₀| ≤ b * scoreSize v) (q : Interpolates V₀ Q₀ L) :
    Interpolates (insert i V₀) (insert f₀ Q₀) (nextCost a b L) := by
  intro v
  obtain ⟨y,z,l,m⟩ := q v
  let x := (readout v f₀ - readout y f₀) / readout w₀ f₀
  refine ⟨y+x • w₀,?_,?_,pivot_bound ha hb lc h t (u y) m (fun r => t (k _ r))⟩
  · intro j f
    have d : j ∉ V₀ := fun b => f (mem_insert_of_mem b)
    simp [z j d,g j f]
  intro r j
  rw [readout_add,readout_smul]
  rcases mem_insert.mp j with rfl|e
  · unfold x
    rw [div_mul_cancel₀ _ t,add_sub_cancel]
  rw [k r e,l r e,mul_zero,add_zero]
end FormalResearch.Discrete.Paths.Fan
