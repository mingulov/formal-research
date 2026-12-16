import FormalResearch.Discrete.FanFiniteSeparation

/-!
# An explicit alphabet-size separation for the same four rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- The four-row example from cluster_four passes every test even on
alphabets growing as 3*floor((5/4)^(3s)), uniformly in density. At the
faster alphabet growth 3*2^(3s) a fixed factor no longer suffices. -/
theorem finite_four :
    (∃ C : ℝ, ∀ k : ℕ, FiniteAll (clusterPattern 3 (3*k+2) (7^(k+1)))
      (3*finiteSize (5/4) (3*(k+1))) C) ∧
    (∀ C : ℝ, ∀ᶠ P : ℝ in 𝓝[>] (1/3), 0 < P ∧ P < 1 ∧
      ∀ᶠ k : ℕ in atTop, ¬ FiniteAt (clusterPattern 3 (3*k+2) (7^(k+1)))
        (3*finiteSize 2 (3*(k+1))) P C) := by
  have b (k : ℕ) : 3*k+2 ≤ 7^(k+1) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  constructor
  · obtain ⟨C,h⟩ := (finite_family_iff (by decide : 2 ≤ 3)
      (by norm_num : (1:ℝ) < 5/4) (by norm_num) b).mpr
      ⟨193/100,2,by norm_num,by norm_num [finiteBound],by norm_num,by
        intro k
        rw [show 3*k+2+1=3*(k+1) by omega,pow_mul]
        push_cast
        have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7)
          (by norm_num : (7:ℝ) ≤ (193/100)^3) (k+1)
        linarith only [a,one_le_pow₀ (n:=k+1) (by norm_num : (1:ℝ) ≤ 7)]⟩
    exact ⟨C,fun k => by rw [show 3*(k+1) = 3*k+2+1 by omega]; exact h k⟩
  intro C
  obtain ⟨x,n,e⟩ := finite_critical (by norm_num : (1:ℝ) < 2) (by decide : 1 ≤ 3)
  have v : x^3 ≤ 7 := by norm_num [finiteBound] at e; linarith
  have y : Tendsto (fun k : ℕ => 3*k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 3*k+2 by omega) tendsto_id
  rw [show (1:ℝ)/3=1/(1+2) by norm_num]
  filter_upwards [finite_near_escape (by decide : 1 ≤ 3) (by norm_num : (1:ℝ) < 2)
    n e.ge C] with P h
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [y.eventually h.2.2] with k hk
  rw [show 3*(k+1) = 3*k+2+1 by omega]
  refine hk _ (b k) ?_
  rw [show 3*k+2+1 = 3*(k+1) by omega,pow_mul]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) v (k+1)).trans (le_add_of_nonneg_right zero_le_one)

end FormalResearch.Discrete.Paths.Fan
