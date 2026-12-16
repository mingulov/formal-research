import FormalResearch.Discrete.FanPermitLetters

/-!
# Fix the nominal power exactly at the midpoint
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_half_root (ha : 1 ≤ a) :
    ∃ P : ℝ, 1/2 ≤ P ∧ P ≤ 1-(1/2:ℝ)/a ∧ P^a = 1/2 := by
  have u : 1/2 ≤ 1-(1/2:ℝ)/a := by
    have z : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 1/2) z]
  have v : (1/2:ℝ)^a ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num) ha
  have w : 1/2 ≤ (1-(1/2:ℝ)/a)^a := by
    linarith only [overlap_half ha (show (0:ℝ) < 1/2 by norm_num) le_rfl le_rfl]
  have c : Continuous (fun x : ℝ => x^a) := continuous_id.pow _
  obtain ⟨P,⟨m,n⟩,e⟩ := intermediate_value_Icc u c.continuousOn
    (show (1/2:ℝ) ∈ Set.Icc ((1/2:ℝ)^a) ((1-(1/2:ℝ)/a)^a) from ⟨v,w⟩)
  exact ⟨P,m,n,e⟩

/-- The earlier law is uniform on the real letters. The later law
has total mass q on the same letters, with the rest on a dummy. -/
def permitTuned (a : ℕ) (q : Law Bool) (P : ℝ) :=
  1/2 ≤ P ∧ P = q.p true * (1 - 1/(2*(a:ℝ))) ∧ P^a = P/2

theorem permit_tune (ha : 2 ≤ a) : ∃ q P, permitTuned a q P := by
  have n : 1 ≤ a := by omega
  have g := overlap_base n (by norm_num : (0:ℝ) < 1/2) le_rfl
  obtain ⟨P,lo,hi,h⟩ := permit_half_root (show 1 ≤ a-1 by omega)
  have w : P ≤ 1-(1/2:ℝ)/a := hi.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left (by norm_num) (show (0:ℝ) < ((a-1:ℕ):ℝ) by exact_mod_cast (show 0 < a-1 by omega))
      (show ((a-1:ℕ):ℝ) ≤ a by exact_mod_cast Nat.sub_le a 1)) _)
  rw [show (1/2:ℝ)/a = 1/(2*(a:ℝ)) by ring] at w g
  let q := coin (P / (1-1/(2*(a:ℝ)))) (div_nonneg (by linarith) g.le) ((div_le_one g).mpr w)
  refine ⟨q,P,lo,(div_mul_cancel₀ P g.ne').symm,?_⟩
  rw [← Nat.sub_add_cancel n,pow_succ,h]
  ring

theorem permit_tuned_density [NeZero (2*a)] {q : Law Bool} (h : permitTuned a q P) :
    Paths.density (permitPriors (2*a) q) permitDifferent = P := by
  rw [permit_density,Nat.cast_mul,Nat.cast_ofNat]
  exact h.2.1.symm

end FormalResearch.Discrete.Paths.Fan
