import FormalResearch.Discrete.FanFlipFibers

/-!
# Factoring the weighted interchange into elementary switches

A mask of paired rows and columns records which transpositions
have been applied. Distinct mask entries affect disjoint cells.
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

variable {f : Fin 2 → X → Fin 6}
variable (L₁ : TwinFiber (f 1) 2 3 A) (L₀ : TwinFiber (f 0) 4 2 B)


def flipMask (M : Finset (A × B)) (z : Fin 2 → X) : Prop :=
  if (L₁.key (z 1),L₀.key (z 0)) ∈ M then predicateSix (trimSix spreadSix) (act f z)
  else predicateSix (trimSix blockSix) (act f z)

omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_hit (M : Finset (A × B)) (x y : X) :
    hit (flipMask L₁ L₀ M) y x =
      if (L₁.key x,L₀.key y) ∈ M then trimSix spreadSix (f 1 x) (f 0 y)
      else trimSix blockSix (f 1 x) (f 0 y) := rfl

theorem flip_only (x y : Fin 6) (h : x ≠ 2 ∧ x ≠ 3 ∨ y ≠ 4 ∧ y ≠ 2) :
    trimSix blockSix x y = trimSix spreadSix x y := by
  fin_cases x <;> fin_cases y <;> simp +decide [trimSix,blockSix,spreadSix,
    firstSix,lastSix,otherSix,commonSix] at h ⊢

omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_off (M : Finset (A × B)) (a : A) (b : B) (x y : X)
    (h : x ≠ L₁.left a ∧ x ≠ L₁.right a ∨ y ≠ L₀.left b ∧ y ≠ L₀.right b) :
    hit (flipMask L₁ L₀ M) y x ↔ hit (flipMask L₁ L₀ (insert (a,b) M)) y x := by
  rw [mask_hit,mask_hit]
  by_cases t : (L₁.key x,L₀.key y) = (a,b)
  · obtain ⟨i,j⟩ := Prod.mk.inj t
    have e : f 1 x ≠ 2 ∧ f 1 x ≠ 3 ∨ f 0 y ≠ 4 ∧ f 0 y ≠ 2 := by
      rcases h with ⟨l,r⟩|⟨l,r⟩
      · subst a
        exact Or.inl ⟨fun u => l (L₁.to_left x u).symm,fun u => r (L₁.to_right x u).symm⟩
      subst b
      exact Or.inr ⟨fun u => l (L₀.to_left y u).symm,fun u => r (L₀.to_right y u).symm⟩
    simp [flip_only _ _ e]
  simp [t]
end FormalResearch.Discrete.Paths.Fan
