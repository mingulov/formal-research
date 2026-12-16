import FormalResearch.Discrete.FanTestField

/-!
# Budgeting the exceptional rows

Pay one identical weight to the two auxiliary atoms and
to each tagged row. Together they cost at most 1/1000.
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


def testTally (g : TestLetter I → ℝ) :=
  g (.inl 4) + g (.inl 5) + ∑ j : I × EvenTag I, g (.inr j)

def taggedWeights (I : Type) [Fintype I] [DecidableEq I] (A B C D u : ℝ) :
    TestLetter I → ℝ
  | .inl i => sixWeights A B C D u u i
  | .inr _ => u

theorem tagged_total (g : TestLetter I → ℝ) (A B C D u : ℝ) :
    ∑ i, taggedWeights I A B C D u i * g i =
      A*g (.inl 0) + B*g (.inl 1) + C*g (.inl 2) + D*g (.inl 3) + u*testTally g := by
  rw [Fintype.sum_sum_type]
  have h : (fun i => taggedWeights I A B C D u (.inl i) * g (.inl i)) =
      sixWeights (A*g (.inl 0)) (B*g (.inl 1)) (C*g (.inl 2)) (D*g (.inl 3))
        (u*g (.inl 4)) (u*g (.inl 5)) := by
    funext i; fin_cases i <;> rfl
  rw [h,six_total]
  simp only [taggedWeights,testTally,← mul_sum]
  ring

def testCount (I : Type) [Fintype I] [DecidableEq I] := testTally (I:=I) fun _ => 1

def tokenSize (I : Type) [Fintype I] [DecidableEq I] := 1/(1000*((Fintype.card I:ℝ)+2)*Fintype.card (EvenTag I))

theorem count_ge (I : Type) [Fintype I] [DecidableEq I] : 2 ≤ testCount I := by
  simp only [testCount,testTally,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (I × EvenTag I))]

theorem token_bounds (I : Type) [Fintype I] [DecidableEq I] :
    0 < tokenSize I ∧ tokenSize I ≤ 1/1000 ∧ tokenSize I * testCount I ≤ 1/1000 := by
  unfold tokenSize
  have n : (0:ℝ) < Fintype.card (EvenTag I) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
  have p : (1:ℝ) ≤ Fintype.card (EvenTag I) := by
    exact_mod_cast (show 1 ≤ Fintype.card (EvenTag I) from
      Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
  have z : (0:ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have g : (0:ℝ) ≤ Fintype.card I * (Fintype.card (EvenTag I):ℝ) :=
    mul_nonneg z n.le
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  simp only [testCount,testTally,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem token_field (I : Type) [Fintype I] [DecidableEq I] : tokenSize I ∈ tagField := by
  unfold tokenSize
  exact tagField.div_mem tagField.one_mem (tagField.mul_mem
    (tagField.mul_mem (ofNat_mem _ _) (tagField.add_mem (natCast_mem _ _) (ofNat_mem _ _)))
    (natCast_mem _ _))

theorem count_field (I : Type) [Fintype I] [DecidableEq I] : testCount I ∈ tagField := by
  unfold testCount testTally
  exact tagField.add_mem (tagField.add_mem tagField.one_mem tagField.one_mem)
    (sum_mem fun _ _ => tagField.one_mem)
end FormalResearch.Discrete.Paths.Fan
