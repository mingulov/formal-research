import FormalResearch.Discrete.FanFlipWeighted

/-!
# An elementary switch preserves the margins

Swap the two diagonals of just one two-by-two submatrix.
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


def OneSwitch (R S : (Fin 2 → V) → Prop) :=
  ∃ x x' y y' : V, x ≠ x' ∧ y ≠ y' ∧
    hit R y x ∧ hit R y' x' ∧ ¬hit R y' x ∧ ¬hit R y x' ∧
    ¬hit S y x ∧ ¬hit S y' x' ∧ hit S y' x ∧ hit S y x' ∧
    ∀ a b, (a ≠ x ∧ a ≠ x' ∨ b ≠ y ∧ b ≠ y') → (hit R b a ↔ hit S b a)

theorem swap_mass [Nonempty V] (x y : V) {F G : V → Prop}
    (l : F x ↔ G y) (r : F y ↔ G x)
    (h : ∀ i, i ≠ x → i ≠ y → (F i ↔ G i)) :
    (uniform V).mass F = (uniform V).mass G := by
  refine Fintype.sum_equiv (Equiv.swap x y) _ _ ?_
  intro i
  by_cases a : i = x
  · simp [a,uniform,l]
  by_cases b : i = y
  · simp [b,uniform,r]
  simp [Equiv.swap_apply_of_ne_of_ne a b,h i a b]

theorem switch_margins [Nonempty V] (h : OneSwitch R R') :
    let p := fun _ : Fin 2 => uniform V
    rowMass p R = rowMass p R' ∧ columnMass p R = columnMass p R' ∧
      Paths.density p R = Paths.density p R' := by
  intro p
  obtain ⟨x,x',y,y',_,_,e,f,g,k,a,b,c,u,z⟩ := h
  have r : rowMass p R = rowMass p R' := by
    funext j
    by_cases m : j=x
    · subst j
      exact swap_mass y y' (iff_of_true e c) (iff_of_false g a)
        (fun i s t => z x i (Or.inr ⟨s,t⟩))
    by_cases n : j=x'
    · subst j
      exact swap_mass y y' (iff_of_false k b) (iff_of_true f u)
        (fun i s t => z x' i (Or.inr ⟨s,t⟩))
    exact congrArg (uniform V).mass (funext fun i => propext (z j i (Or.inl ⟨m,n⟩)))
  refine ⟨r,?_,?_⟩
  · funext j
    by_cases m : j=y
    · subst j
      exact swap_mass x x' (iff_of_true e u) (iff_of_false k a)
        (fun i s t => z i y (Or.inl ⟨s,t⟩))
    by_cases n : j=y'
    · subst j
      exact swap_mass x x' (iff_of_false g b) (iff_of_true f c)
        (fun i s t => z i y' (Or.inl ⟨s,t⟩))
    exact congrArg (uniform V).mass (funext fun i => propext (z i j (Or.inr ⟨m,n⟩)))
  rw [← row_mean,← row_mean]
  exact congrArg (p 1).av r
end FormalResearch.Discrete.Paths.Fan
