import FormalResearch.Discrete.FanResponseProfile

/-!
# Stability and uniqueness under measurement error

Any two profiles consistent with the data are close. At
total error less than half the lower frame constant, their
integer degree counts agree exactly.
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


variable {v q₀ : Mobile m P → ℝ} {M₀ : Finset (Mobile m P → ℝ)}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}


def readError (T : Finset (X → ℝ)) (z : (X → ℝ) → ℝ) (v : X → ℝ) :=
  ∑ r ∈ T, |readout v r - z r|

theorem read_stability {T : Finset (X → ℝ)}
    (l : ∀ v, a*scoreSize v ≤ measurements T v) (z : (X → ℝ) → ℝ) (v w : X → ℝ) :
    a * scoreSize (v-w) ≤ readError T z v + readError T z w := by
  refine (l _).trans ?_
  rw [readError,readError,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [readout_sub,abs_sub_comm (readout w r) (z r)]
  exact abs_sub_le _ _ _

theorem count_round {i j : ℕ} (h : |(i:ℝ)-j| < 1) : i = j := by
  obtain ⟨x,y⟩ := abs_lt.mp h
  have v : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith only [x])
  have w : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith only [y])
  omega

theorem profile_decode (h : 0 < a) (l : ∀ v, a*scoreSize v ≤ measurements M₀ v)
    (z : (Mobile m P → ℝ) → ℝ)
    (x : readError M₀ z (mobileProfile D m P) < a/2)
    (y : readError M₀ z (mobileProfile D' m P) < a/2) :
    ∀ j, j ≤ m → 2 ≤ j → ¬FullMixed j P → degreeCount D j = degreeCount D' j := by
  have b := read_stability l z (mobileProfile D m P) (mobileProfile D' m P)
  have f : scoreSize (mobileProfile D m P - mobileProfile D' m P) < 1 :=
    (mul_lt_mul_iff_right₀ h).mp (by linarith only [x,y,b])
  intro j u t v
  let i : Mobile m P := ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),t,v⟩⟩
  exact count_round ((scoreSize_single _ i).trans_lt f)
end FormalResearch.Discrete.Paths.Fan
