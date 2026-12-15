import FormalResearch.Discrete.FanForestOR

/-!
# The common-parameter minimum at fixed density

A single binary OR input is worst for the entire forest. In
particular one cannot choose a different target for each degree.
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


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


theorem forest_cont (D : Pattern 2 I E) (hp : 0 < P) (pl : P < 1) :
    ContinuousOn (forestValue D P) (Set.Icc 0 1) := by
  apply continuousOn_finsetProd (f:=fun i => orValue (children D i).card P) univ
  exact fun _ _ => orValue_cont _ hp pl

theorem forest_exact (g : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    IsLeast (forestValue D P '' Set.Icc 0 1) (optimumAt D P)⁻¹ ∧
    AtDensity D P (optimumAt D P) ∧
    ∃ α β : Law Bool, Paths.density (sides α β) binary = P ∧
      ∀ C : ℝ, Atomic D (sides α β) binary C ↔ optimumAt D P ≤ C := by
  obtain ⟨q,hq,z⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (forest_cont D hp pl)
  obtain ⟨α,β,e,b⟩ := forest_target g hp pl hq
  have t : AtDensity D P (forestValue D P q)⁻¹ :=
    forest_sufficient g hp pl (forestValue_pos _ hp pl hq) (isMinOn_iff.mp z)
  have f : optimumAt D P = (forestValue D P q)⁻¹ := by
    refine le_antisymm (optimumAt_le t hp pl.le) (le_csInf ⟨_,t⟩ ?_)
    intro C c
    change AtDensity D P C at c
    exact (b C).mp (c _ _ e)
  rw [f,inv_inv]
  refine ⟨⟨⟨q,hq,rfl⟩,?_⟩,t,α,β,e,b⟩
  rintro _ ⟨v,hv,rfl⟩
  exact isMinOn_iff.mp z _ hv

theorem forest_test_iff (g : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    AtDensity D P C ↔ ∀ α β : Law Bool, Paths.density (sides α β) binary = P →
      Atomic D (sides α β) binary C := by
  refine ⟨fun h _ _ e => h _ _ e,?_⟩
  intro h
  obtain ⟨_,t,α,β,e,b⟩ := forest_exact g hp pl
  intro V _ p R f
  exact enlarge (t _ _ f) ((b C).mp (h α β e))
end FormalResearch.Discrete.Paths.Fan
