import FormalResearch.Discrete.FanDichotomyProbe

/-!
# Sharp binary width threshold for a common factor over every density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n : ι → ℕ}

theorem dichotomy_joint (hd : 1 ≤ d) (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern d (m k) (n k)) 2 C) ↔
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k, (n k:ℝ)+1 ≤ K*((m k:ℝ)+1)*2^(m k+1) := by
  let ρ : ι × {P : ℝ // 0 < P} → ℝ := fun z => z.2.val
  have u := dichotomy_iff hd (fun z : ι × {P : ℝ // 0 < P} => s z.1)
    (show ∀ z, 0 < ρ z from fun z => z.2.property)
  constructor
  · rintro ⟨C,f⟩
    obtain ⟨K,g⟩ := u.mp ⟨C,fun z => f z.1 z.2.property⟩
    refine ⟨max 1 (2*K),le_max_left _ _,?_⟩
    intro k
    obtain ⟨P,p,_,y⟩ := dichotomy_probe (m k) (n k+1)
    have a : dichotomyScore (m k+1) (n k+1) P ≤ K := g (k,⟨P,p⟩)
    rw [Nat.cast_add,Nat.cast_one] at y
    exact y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) (le_max_right _ _))
      (by positivity)) (by positivity))
  rintro ⟨K,c,f⟩
  obtain ⟨C,g⟩ := u.mpr ⟨2*K,fun z =>
    dichotomy_width z.2.property c (by push_cast; exact f z.1)⟩
  exact ⟨C,fun k {P} p => g (k,⟨P,p⟩)⟩

end FormalResearch.Discrete.Paths.Fan
