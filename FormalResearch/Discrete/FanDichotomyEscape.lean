import FormalResearch.Discrete.FanDichotomyExamples

/-!
# Noncommuting density and width bounds on a fixed three-letter alphabet
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_escape (hd : 1 ≤ d) (C : ℝ) :
    ∀ᶠ P : ℝ in 𝓝[>] (1/2), 1/2 < P ∧ P < 1 ∧
      ∀ᶠ m : ℕ in atTop, ¬ FiniteAt (clusterPattern d m (dichotomyWidth 0 m)) 3 P C := by
  obtain ⟨δ,Q,n,l,z,q,t,w⟩ := dichotomy_window (max 1 C)
  have a : ∀ᶠ P : ℝ in 𝓝[>] (1/2), P ≤ Q :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds q)
  have b : ∀ᶠ P : ℝ in 𝓝[>] (1/2), 1/2 < P := self_mem_nhdsWithin
  filter_upwards [a,b] with P pl p
  refine ⟨p,pl.trans_lt t,?_⟩
  have g : 1 < 2*P := by linarith
  have h := tendsto_pow_atTop_atTop_of_one_lt g
  filter_upwards [h.eventually (eventually_gt_atTop (4*max 1 C/(δ*P/2*(δ/2))))] with m hm
  intro v
  obtain ⟨s,e⟩ := dichotomy_widths 0 m
  have u := dichotomy_cost (cluster_shape hd s) (by linarith : 0 < P) (pl.trans t.le)
    (le_max_left _ _) n l z (w P p.le pl) (phase_weaken v le_rfl (le_max_right _ _))
  obtain ⟨_,i,j⟩ := cluster_sizes d m (dichotomyWidth 0 m)
  rw [i,j] at u
  push_cast at u
  rw [e,pow_zero,one_mul,← mul_pow] at u
  exact hm.not_ge ((pow_le_pow_right₀ g.le (Nat.le_succ _)).trans u)

/-- At b = 2^a two letters pass jointly, every fixed finite cap passes
uniformly up to and including one half, and every fixed density passes.
Already three letters rule out joint boundedness. -/
theorem dichotomy_separation (hd : 2 ≤ d) (M : ℕ) :
    (∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (dichotomyWidth 0 m)) 2 C) ∧
    (∃ C : ℝ, ∀ P : ℝ, 0 < P → P ≤ 1/2 → ∀ m,
      FiniteAt (clusterPattern d m (dichotomyWidth 0 m)) M P C) ∧
    (∀ P : ℝ, 0 < P → ∃ C : ℝ, ∀ m,
      FiniteAt (clusterPattern d m (dichotomyWidth 0 m)) M P C) ∧
    (∀ C : ℝ, ∀ᶠ P : ℝ in 𝓝[>] (1/2), 1/2 < P ∧ P < 1 ∧
      ∀ᶠ m : ℕ in atTop, ¬ FiniteAt (clusterPattern d m (dichotomyWidth 0 m)) 3 P C) ∧
    ¬ (∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (dichotomyWidth 0 m)) 3 C) := by
  have a : 1 ≤ d := by omega
  refine ⟨dichotomy_binary a (by decide),dichotomy_critical hd M,?_,dichotomy_escape a,?_⟩
  · intro P hp
    rcases le_or_gt P (1/2) with l|l
    · obtain ⟨C,f⟩ := dichotomy_critical hd M
      exact ⟨C,f P hp l⟩
    obtain ⟨C,f⟩ := phase_high hd l
    refine ⟨C,?_⟩
    intro m V _ _ p R e
    exact f _ _ _ _ _ _ (cluster_shape a (dichotomy_widths 0 m).1)
      (cluster_sizes ..).1 p R e
  rintro ⟨C,f⟩
  obtain ⟨P,p,_,v⟩ := (dichotomy_escape a C).exists
  obtain ⟨m,h⟩ := v.exists
  exact h (f m (by linarith : 0 < P))

end FormalResearch.Discrete.Paths.Fan
