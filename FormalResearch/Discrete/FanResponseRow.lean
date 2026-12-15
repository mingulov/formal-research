import FormalResearch.Discrete.FanDegreeLower

/-!
# Finite linear measurements on degree scores

Coordinate operations for choosing a fixed set of probes,
independently of the score to be recovered.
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


variable {F₀ : (X → ℝ) → Prop} {V₀ : Finset X} {Q₀ : Finset (X → ℝ)}
variable {u₀ v₀ w₀ f₀ : X → ℝ} {a₀ b₀ : ℝ}


def readout (v r : X → ℝ) := ∑ i, v i * r i

def measurements (T : Finset (X → ℝ)) (v : X → ℝ) := ∑ r ∈ T, |readout v r|

omit [Fintype X] in
def OnCoords (S : Finset X) (v : X → ℝ) := ∀ i, i ∉ S → v i = 0

def Separates (S : Finset X) (T : Finset (X → ℝ)) :=
  ∀ v, OnCoords S v → (∀ r ∈ T, readout v r = 0) → v = 0

def Interpolates (S : Finset X) (T : Finset (X → ℝ)) (K : ℝ) :=
  ∀ v, ∃ u, OnCoords S u ∧ (∀ r ∈ T, readout u r = readout v r) ∧
    scoreSize u ≤ K * measurements T v

theorem readout_add (u v r : X → ℝ) : readout (u+v) r = readout u r + readout v r := by
  simp only [readout,Pi.add_apply,add_mul,sum_add_distrib]

theorem readout_sub (u v r : X → ℝ) : readout (u-v) r = readout u r - readout v r := by
  simp only [readout,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem readout_smul (t : ℝ) (u r : X → ℝ) : readout (t • u) r = t * readout u r := by
  simp only [readout,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem readout_comm (u r : X → ℝ) : readout u r = readout r u :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem scoreSize_add (u v : X → ℝ) : scoreSize (u+v) ≤ scoreSize u + scoreSize v := by
  rw [scoreSize,scoreSize,scoreSize,← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem scoreSize_smul (t : ℝ) (v : X → ℝ) : scoreSize (t • v) = |t| * scoreSize v := by
  simp only [scoreSize,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem measurements_nn (T : Finset (X → ℝ)) (v : X → ℝ) : 0 ≤ measurements T v :=
  sum_nonneg fun _ _ => abs_nonneg _
end FormalResearch.Discrete.Paths.Fan
