import FormalResearch.Discrete.FanPadExact

/-!
# Embedding the switch path and keeping all letters live

The added diagonal cells guarantee positive new row and
column counts even when the frame has no other incidences.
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

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


omit [Fintype X] [Fintype Y] in
theorem framed_switch (M : Finset ((X ⊕ Y) × (X ⊕ Y))) (h : OneSwitch H₁ H₂) :
    OneSwitch (framed M H₁) (framed M H₂) := by
  obtain ⟨x,x',y,y',r,t,a,b,c,l,u,v,i,j,f⟩ := h
  refine ⟨.inl x,.inl x',.inl y,.inl y',fun e => r (Sum.inl_injective e),
    fun e => t (Sum.inl_injective e),
    a,b,c,l,u,v,i,j,?_⟩
  rintro (q|q) (w|w) g
  · exact f q w (by simpa using g)
  all_goals exact Iff.rfl

omit [Fintype X] [Fintype Y] in
theorem framed_switches (M : Finset ((X ⊕ Y) × (X ⊕ Y))) (h : SwitchBudget k H₁ H₂) :
    SwitchBudget k (framed M H₁) (framed M H₂) := by
  induction h with
  | same => exact .same _ _
  | step _ u ih => exact .step ih (framed_switch M u)

theorem uniform_live [Nonempty X] (F : X → Prop) :
    0 < (uniform X).mass F ↔ ∃ x, F x := by
  rw [mass_uniform,lt_div_iff₀ (by positivity),zero_mul,Nat.cast_pos,Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨x,h⟩⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨⟨x,h⟩⟩⟩

theorem framed_active [Nonempty X] (h : ExactFrame M P) (a : ActiveLetters (uniformPair X) H₁) :
    ActiveLetters (uniformPair (X ⊕ Y)) (framed M H₁) := by
  intro i
  unfold rowMass columnMass uniformPair
  rw [uniform_live,uniform_live]
  cases i with
  | inl x =>
    obtain ⟨y,r⟩ := (uniform_live _).mp (a x).1
    obtain ⟨z,t⟩ := (uniform_live _).mp (a x).2
    exact ⟨⟨.inl y,r⟩,⟨.inl z,t⟩⟩
  | inr x =>
    have u : (Sum.inr x,Sum.inr x) ∈ M := h.1 (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    exact ⟨⟨.inr x,u⟩,⟨.inr x,u⟩⟩
end FormalResearch.Discrete.Paths.Fan
