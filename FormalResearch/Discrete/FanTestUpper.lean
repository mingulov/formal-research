import FormalResearch.Discrete.FanTestVolume

/-!
# Which indexed intersections suffice?

Positive row intersections alone, through order k, recover
all columns up to permutation as soon as the number of
columns is strictly less than two to the k.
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


variable {m : ℕ}


variable {F₁ F₂ : X → I → Bool} {U₀ V₀ : Finset X} {o : I → Bool}


def SameIntersections (k : ℕ) (H G : X → V → Prop) :=
  ∀ S : Finset X, S.card ≤ k →
    (univ.filter (fun y => ∀ x ∈ S, H x y)).card = (univ.filter (fun y => ∀ x ∈ S, G x y)).card

theorem cast_tests {H G : X → V → Prop} (h : SameIntersections k H G) :
    TestCounts k univ univ (fun y x => decide (H x y)) (fun y x => decide (G x y)) := by
  intro S s
  have t (F : X → V → Prop) :
      univ.filter (fun y => allOnes S (fun x => decide (F x y))) =
      univ.filter (fun y => ∀ x ∈ S, F x y) := by
    apply filter_congr
    intro x _
    simp [allOnes]
  rw [t H,t G]
  exact h S s

theorem intersection_permutation {H G : X → V → Prop}
    (h : SameIntersections k H G) (z : Fintype.card V < 2^k) :
    ∃ σ : Equiv.Perm V, ∀ i j, G i (σ j) ↔ H i j := by
  obtain ⟨σ,r⟩ := tests_permute (X:=V) (I:=X) (cast_tests h) z
  exact ⟨σ,fun i j => by simpa using congrFun (r j) i⟩

theorem permute_uniform [Nonempty V] (σ : Equiv.Perm V) : (uniform V).map σ = uniform V := by
  apply same_law
  intro y
  rw [← Law.mass_single,Law.mass_map]
  simp only [← Equiv.eq_symm_apply,Law.mass_single]
  rfl

theorem intersection_prices [Nonempty V]
    (h : SameIntersections k (fun x y => hit R y x) (fun x y => hit R' y x))
    (z : Fintype.card V < 2^k) (e : 0 < Paths.density (uniformPair V) R') :
    Atomic D (uniformPair V) R C ↔ Atomic D (uniformPair V) R' C := by
  obtain ⟨σ,u⟩ := intersection_permutation h z
  let f : Fin 2 → V → V := sides id (σ : V → V)
  have k : (fun j => ((uniformPair V) j).map (f j)) = uniformPair V := by
    funext j
    fin_cases j
    · exact permute_uniform σ
    exact permute_uniform (Equiv.refl _)
  have l : (fun x => R' (act f x)) = R := by
    funext x
    have a : sides (x 1) (x 0) = x := by funext j; fin_cases j <;> rfl
    have b : act f x = sides (x 1) (σ (x 0)) := by funext j; fin_cases j <;> rfl
    exact propext (by rw [b]; exact (u _ _).trans (iff_of_eq (congrArg R a)))
  have t := clone_iff (A:=D) (C:=C) (uniformPair V) f R' (by rwa [k])
  rwa [k,l] at t
end FormalResearch.Discrete.Paths.Fan
