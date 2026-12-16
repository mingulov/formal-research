import FormalResearch.Discrete.FanPhasePlain

/-!
# Select only the earlier sites the available alphabet can pay for
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ} {m : ℕ}

theorem phase_size_mono (ht : 1 < t) (u : k ≤ a) :
    finiteSize t k ≤ finiteSize t a :=
  Nat.floor_mono (pow_le_pow_right₀ ht.le u)

theorem phase_trim (ht : 1 < t) (n : 0 < α) (g : α < γ) (d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ a m : ℕ, N < m → m ≤ finiteSize t a →
      ∃ l : ℕ, l ≤ a ∧ (m:ℝ) ≤ t^l ∧ (l:ℝ)/m ≤ (γ-α)*α^(d-1) := by
  obtain ⟨b,w⟩ := finite_gap ht n (show α < (α+γ)/2 by linarith only [g]) d
  let B := max b 1
  refine ⟨finiteSize t B,(finite_size ht B).1,?_⟩
  intro a m l u
  have e : ∃ k, m ≤ finiteSize t k := ⟨a,u⟩
  let j := Nat.find e
  have hj : m ≤ finiteSize t j := Nat.find_spec e
  have jb : B < j := lt_of_not_ge fun z => l.not_ge (hj.trans (phase_size_mono ht z))
  have ej : (m:ℝ) ≤ t^j :=
    (Nat.cast_le.mpr hj).trans (finite_size ht j).2.2
  refine ⟨j,Nat.find_min' e u,ej,?_⟩
  have b₁ : b ≤ B := le_max_left _ _
  have b₂ : 1 ≤ B := le_max_right _ _
  have y : finiteSize t (j-1) ≤ m :=
    le_of_not_ge (Nat.find_min e (show j-1 < j by omega))
  have x := w (j-1) (by omega)
  have f : (j:ℝ) ≤ 2*((j-1:ℕ):ℝ) := by exact_mod_cast (show j ≤ 2*(j-1) by omega)
  have z := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (j-1))
    (by exact_mod_cast (finite_size ht (j-1)).1 : (0:ℝ) < finiteSize t (j-1))
    (Nat.cast_le.mpr y)
  have i := div_le_div_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) m)
  rw [mul_div_assoc] at i
  linarith only [x,z,i]

end FormalResearch.Discrete.Paths.Fan
