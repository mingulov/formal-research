import FormalResearch.Discrete.FanFlipSize

/-!
# Live square matrices separated by a single elementary switch

The initial matrix size depends only on the arity and density.
All multiples are admissible without further conditions.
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

variable {R' : (Fin 2 → V) → Prop} {A B : Type} [Fintype A] [Fintype B]


theorem pivotal_unit {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1)
    (f : ¬FullMixed d P) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ k : ℕ, ∀ [NeZero k],
      ∃ R S, UnitSwitch (starCopies 1 d) (fun _ => uniform (Fin (N*k))) P R S := by
  obtain ⟨q,r⟩ := flip_window hd hp pl f
  obtain ⟨u,τ,s,g,h⟩ := flip_parameters hd hp pl r
  obtain ⟨X,_,_,a,b⟩ := clone_pair (exact_six_rational g s)
  refine ⟨Fintype.card X,inferInstance,?_⟩
  intro k _
  obtain ⟨l,e⟩ := clone_repeat a b k
  exact flip_lift hp g s e (flip_at hd pl f r s g h)

theorem pivotal_forest {P : ℚ} (g : DisjointStars D) (hd : 2 ≤ largestBranch D)
    (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) (f : ¬FullMixed (largestBranch D) P) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ k : ℕ, ∀ [NeZero k],
      ∃ R S, UnitSwitch D (fun _ => uniform (Fin (N*k))) P R S := by
  obtain ⟨N,z,t⟩ := pivotal_unit hd hp pl f
  refine ⟨N,z,?_⟩
  intro k _
  obtain ⟨R,S,l,a,w⟩ := t k
  exact ⟨R,S,l,a,flip_forest g hd rfl hp pl w⟩

def SwitchStable (D : Pattern 2 I E) (P : ℝ) :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (R S : (Fin 2 → X) → Prop),
    ¬UnitSwitch D (fun _ => uniform X) P R S

theorem switch_stable_iff {P : ℚ} (g : DisjointStars D) (hd : 2 ≤ largestBranch D)
    (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) :
    SwitchStable D P ↔ FullMixed (largestBranch D) P := by
  constructor
  · intro l
    by_contra f
    obtain ⟨N,_,h⟩ := pivotal_forest g hd hp pl f
    obtain ⟨R,S,k⟩ := h 1
    exact l _ R S k
  intro f X _ _ R S h
  have t := (uniform_margins_iff g hp pl).mpr ((max_switch D hd hp pl).mpr f)
  obtain ⟨_,_,e,e',a,b,k,z⟩ := h
  exact t X R S ⟨e,e',a,b,1,k,z⟩
end FormalResearch.Discrete.Paths.Fan
