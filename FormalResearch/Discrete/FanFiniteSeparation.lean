import FormalResearch.Discrete.FanFiniteJump

/-!
# Pointwise bounded but not jointly bounded in density and width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x : ℝ}

theorem finite_critical_escape (hd : 1 ≤ d) (ht : 1 < t) (nx : 1 < x)
    (g : 1 ≤ x^d*finiteBound d t) (C : ℝ) :
    ∀ᶠ P : ℝ in 𝓝[>] (1/(1+t)), 0 < P ∧ P < 1 ∧
      ∀ᶠ m : ℕ in atTop, ¬ FiniteAt (clusterPattern d m (clusterWidth x m))
        (3*finiteSize t (m+1)) P C := by
  filter_upwards [finite_near_escape hd ht nx g C] with P h
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with m hm
  exact hm _ (cluster_width nx m).1 (cluster_width nx m).2.1

/-- With this exponential alphabet cap the quantifiers on density
and simultaneous constant genuinely do not commute. The fixed-density
price stays bounded all the way to the switch from below, including at
the switch itself, and diverges when it is approached from above. -/
theorem finite_separation (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d) :
    ∃ x : ℝ, 1 < x ∧ x^d*finiteBound d t = 1 ∧
      (∀ P : ℝ, 0 < P → P ≤ 1 → ∃ C : ℝ, ∀ m,
        FiniteAt (clusterPattern d m (clusterWidth x m)) (3*finiteSize t (m+1)) P C) ∧
      (∃ C : ℝ, ∀ P : ℝ, 0 < P → P ≤ 1/(1+t) → ∀ m,
        FiniteAt (clusterPattern d m (clusterWidth x m)) (3*finiteSize t (m+1)) P C) ∧
      (∀ C : ℝ, ∀ᶠ P : ℝ in 𝓝[>] (1/(1+t)), 0 < P ∧ P < 1 ∧
        ∀ᶠ m : ℕ in atTop, ¬ FiniteAt (clusterPattern d m (clusterWidth x m))
          (3*finiteSize t (m+1)) P C) ∧
      ¬ (∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (clusterWidth x m))
        (3*finiteSize t (m+1)) C) := by
  have a : 1 ≤ d := by omega
  obtain ⟨x,n,g⟩ := finite_critical ht a
  refine ⟨x,n,g,fun _ => finite_critical_at hd ht lt n g.le,
    finite_below_critical hd ht n g.le,finite_critical_escape a ht n g.ge,?_⟩
  rintro ⟨C,h⟩
  obtain ⟨P,hp,_,l⟩ := (finite_critical_escape a ht n g.ge C).exists
  obtain ⟨m,v⟩ := l.exists
  exact v (h m hp)

end FormalResearch.Discrete.Paths.Fan
