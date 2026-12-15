import FormalResearch.Discrete.FanResponseMinimal

/-!
# Normalized row differences from elementary switches

Scale each observation by the number of cells divided by
the switch budget. This keeps both estimates independent
of the matrix size and budget.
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


def switchRow (m : ℕ) (P : ℝ) (k : ℕ) (p : Fin 2 → Law V)
    (R S : (Fin 2 → V) → Prop) (i : Mobile m P) :=
  (logTariff i.val p R - logTariff i.val p S) * (Fintype.card V:ℝ)^2 / k

def LegalRow (n k : ℕ) (u : Mobile m P → ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
    let p := uniformPair X
    Fintype.card X = n ∧ SwitchBudget k R S ∧ (k = 1 → OneSwitch R S) ∧
    ActiveLetters p R ∧ Paths.density p R = P ∧ u = switchRow m P k p R S

theorem readout_score (v : Mobile m P → ℝ) (k : ℕ) (p : Fin 2 → Law V)
    (R S : (Fin 2 → V) → Prop) :
    readout v (switchRow m P k p R S) =
      (logScore v p R - logScore v p S) * (Fintype.card V:ℝ)^2 / k := by
  rw [readout,logScore,logScore,← sum_sub_distrib,sum_mul,sum_div]
  exact sum_congr rfl fun _ _ => by unfold switchRow; ring

theorem readout_abs (v : Mobile m P → ℝ) (k : ℕ) (p : Fin 2 → Law V)
    (R S : (Fin 2 → V) → Prop) :
    |readout v (switchRow m P k p R S)| =
      |logScore v p R - logScore v p S| * (Fintype.card V:ℝ)^2 / k := by
  rw [readout_score,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (Fintype.card V:ℝ)),abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]

theorem switch_row_upper (hp : 0 < P) (pl : P < 1)
    (h : 0 < k) (t : LegalRow n k q₀) (v : Mobile m P → ℝ) :
    |readout v q₀| ≤ (2*scoreRate m P)*scoreSize v := by
  obtain ⟨X,_,_,R,S,_,u,_,_,e,rfl⟩ := t
  rw [readout_abs,div_le_iff₀ (by positivity)]
  exact (le_div_iff₀ (by positivity)).mp (score_switch_upper v hp pl e u)
end FormalResearch.Discrete.Paths.Fan
