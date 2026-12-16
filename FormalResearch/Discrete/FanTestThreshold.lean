import FormalResearch.Discrete.FanTestExactSize

/-!
# Logarithmic threshold, up to a secondary logarithm

At fixed density one third, the minimum square side needed
to hide a change of fork feasibility through order k is
between 2^k and an explicit quartic polynomial times 2^k.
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


theorem test_pair_lower [Nonempty V] (v : TestPair k R R') :
    2^k ≤ Fintype.card V := by
  by_contra! h
  have t := intersection_prices (D:=starCopies 1 2) (C:=1) (R:=R) (R':=R')
    (patterns_intersect v.2.2.1.1) h (by rw [v.2.1]; norm_num)
  exact v.2.2.2.1 (t.mpr v.2.2.2.2)

theorem signs_le (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (EvenTag I) ≤ 2^Fintype.card I := by
  have h : Fintype.card (EvenTag I) ≤ Fintype.card (I → ZMod 2) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa only [Fintype.card_fun,ZMod.card] using h

theorem cloneWidth_le (l : Fintype.card I ≤ k+4) :
    cloneWidth I ≤ 3000000000*(k+6)^4 * 2^k := by
  have t := (signs_le I).trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) l)
  have f : fillerIndex I ≤ 14*(k+6) := by unfold fillerIndex; omega
  have g : rowMesh I ≤ 96*(k+6) := by unfold rowMesh; omega
  have u : tagTokens I ≤ 1000*(k+6)*2^(k+4) := by
    exact Nat.mul_le_mul (by omega) t
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul u (Nat.mul_le_mul g g)) f) ?_
  rw [pow_add]
  calc
    _ = 2064384000*(k+6)^4*2^k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem intersection_threshold (k : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n), 2^k ≤ n ∧ n ≤ 3000000000*(k+6)^4 * 2^k ∧
      ∀ (m : ℕ) [NeZero m], n ∣ m → ∃ R S : (Fin 2 → Fin m) → Prop, TestPair k R S := by
  let r := 2*((k+2)/2)+2
  have g : 2 < r := by unfold r; omega
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have h : a ≠ b := fun t => Nat.zero_ne_one (congrArg Fin.val t)
  let n := cloneWidth (Fin r)
  have p : NeZero n := ⟨(cloneWidth_pos (Fin r)).ne'⟩
  have v (m : ℕ) [NeZero m] (d : n ∣ m) : ∃ R S : (Fin 2 → Fin m) → Prop, TestPair k R S := by
    apply test_uniform_size h _ _ _ d
    · rwa [Fintype.card_fin]
    · rw [Fintype.card_fin]; exact ⟨(k+2)/2+1,by unfold r; omega⟩
    rw [Fintype.card_fin]; unfold r; omega
  obtain ⟨R,S,w⟩ := v n (dvd_refl _)
  exact ⟨n,p,by simpa using test_pair_lower w,
    cloneWidth_le (I:=Fin r) (by rw [Fintype.card_fin]; unfold r; omega),@v⟩
end FormalResearch.Discrete.Paths.Fan
