import FormalResearch.Discrete.FanFlipUniform

/-!
# One elementary switch: unit versus exponential

At each admissible multiple the same two matrices work for every
copy count. The base of the exponential may depend on the size.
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


theorem pivotal_amplification {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1)
    (f : ¬FullMixed d P) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ k : ℕ, ∀ [NeZero k],
      let p := fun _ : Fin 2 => uniform (Fin (N*k))
      ∃ R S, UnitSwitch (starCopies 1 d) p P R S ∧
        ∃ B, 1 < B ∧ ∀ t : ℕ, Atomic (starCopies t d) p S 1 ∧
          ∀ C, Atomic (starCopies t d) p R C ↔ B^t ≤ C := by
  obtain ⟨N,z,t⟩ := pivotal_unit hd hp pl f
  refine ⟨N,z,?_⟩
  intro k _ p
  obtain ⟨R,S,w⟩ := t k
  refine ⟨R,S,w,?_⟩
  obtain ⟨_,_,e,e',_,_,u,v⟩ := w
  obtain ⟨B,h,a⟩ := copies_positive_at hd hp pl e v
  exact ⟨B,h,fun m => ⟨copies_unit_at hd hp pl e' u m,a m⟩⟩

theorem unit_switch_threshold (g : DisjointStars D) (hd : 2 ≤ largestBranch D) :
    let d := largestBranch D
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ overlapProfile d v = 1 ∧
      (d-1:ℝ)/d < 1/(1+v) ∧ 1/(1+v) < (d:ℝ)/(d+1) ∧
      ∀ P : ℚ, 0 < (P:ℝ) → (P:ℝ) < 1 → (SwitchStable D P ↔ 1/(1+v) ≤ (P:ℝ)) := by
  obtain ⟨v,⟨a,b,e⟩,_⟩ := unique_overlap_root hd
  obtain ⟨s,t,k⟩ := overlap_threshold hd a b e
  exact ⟨v,a,b,e,s,t,fun P hp pl => (switch_stable_iff g hd hp pl).trans (k P hp pl)⟩
end FormalResearch.Discrete.Paths.Fan
