import FormalResearch.Discrete.FanTestPool

/-!
# Every fixed order misses a fork decision

At density one third, for arbitrarily large tested order,
all indexed signed intersections agree on both sides, but
one fork has a unit sampler and the other does not.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}



variable [DecidableEq X] {Ω Λ : Finset X} {ξ₀ : Law (X → TestLetter I)}
variable {pick : (X → TestLetter I) → TestLetter I}
variable {extra : TestLetter I → Law (X → TestLetter I)}

theorem test_unit (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (e : Even (Fintype.card I)) :
    Atomic (starCopies 1 2) (sides (tagEarlier h) (tagLater a₁ a₂)) (parityRule a₁ a₂ 1) 1 := by
  have t := star_prepaid (one_copy (by decide : 0 < 2)) (by norm_num : (0:ℝ) < 1/3)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (test_density h l 1)
    (tag_prepaid h l e (copies_active _ _))
  rwa [inv_one] at t

def TestPair (k : ℕ) {V : Type} [Fintype V] [Nonempty V] (R S : (Fin 2 → V) → Prop) :=
  Paths.density (uniformPair V) R = 1/3 ∧ Paths.density (uniformPair V) S = 1/3 ∧
  DoublePatterns k R S ∧ ¬Atomic (starCopies 1 2) (uniformPair V) R 1 ∧
  Atomic (starCopies 1 2) (uniformPair V) S 1

theorem test_pair (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (e : Even (Fintype.card I))
    (u : k+1 < Fintype.card I) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (R S : (Fin 2 → V) → Prop), TestPair k R S := by
  let p := sides (tagEarlier h) (tagLater a₁ a₂)
  have t : ∀ i, RationalLaw (p i) := by
    intro i
    fin_cases i
    · exact later_rational _ _
    exact earlier_rational h
  obtain ⟨V,_,_,f,z⟩ := clone_pair t
  let R (δ : ZMod 2) := fun x => parityRule a₁ a₂ δ (act f x)
  have d (δ : ZMod 2) : Paths.density (uniformPair V) (R δ) = 1/3 := by
    unfold R
    rw [coarse_density]
    change Paths.density (fun i => (uniform V).map (f i)) _ = _
    rw [z]
    exact test_density h l _
  have g (δ : ZMod 2) : Atomic (starCopies 1 2) (uniformPair V) (R δ) 1 ↔
      Atomic (starCopies 1 2) p (parityRule a₁ a₂ δ) 1 := by
    have r : 0 < Paths.density (fun i => (uniform V).map (f i)) (parityRule a₁ a₂ δ) := by
      rw [z]
      exact lt_of_lt_of_eq (by norm_num) (test_density h l _).symm
    have b := clone_iff (A:=starCopies 1 2) (C:=1) (uniformPair V) f (parityRule a₁ a₂ δ) r
    change Atomic _ (uniformPair V) (R δ) _ ↔
      Atomic _ (fun i => (uniform V).map (f i)) _ _ at b
    rwa [z] at b
  exact ⟨V,inferInstance,inferInstance,R 0,R 1,d 0,d 1,
    parity_clone _ _ (earlier_flat h) (later_flat _ _) u f z,
    mt (g 0).mp (test_nonunit h l e),(g 1).mpr (test_unit h l e)⟩

theorem intersections_fail (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (R S : (Fin 2 → V) → Prop), TestPair k R S := by
  let a : Fin (2*k+4) := ⟨0,by omega⟩
  let b : Fin (2*k+4) := ⟨1,by omega⟩
  apply test_pair (a₁:=a) (a₂:=b)
  · exact fun h => Nat.zero_ne_one (congrArg Fin.val h)
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact ⟨k+2,by omega⟩
  rw [Fintype.card_fin]; omega
end FormalResearch.Discrete.Paths.Fan
