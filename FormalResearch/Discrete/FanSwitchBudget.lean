import FormalResearch.Discrete.FanSensitivitySwitch

/-!
# A budget of elementary switches

Allow at most k interchanges. Their order and support may be
arbitrary; in particular, cells may be revisited.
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


inductive SwitchBudget : ℕ → ((Fin 2 → V) → Prop) → ((Fin 2 → V) → Prop) → Prop
  | same (k : ℕ) (R : (Fin 2 → V) → Prop) : SwitchBudget k R R
  | step {k : ℕ} {R S T : (Fin 2 → V) → Prop} :
      SwitchBudget k R S → OneSwitch S T → SwitchBudget (k+1) R T

omit [Fintype V] in
theorem SwitchBudget.mono (h : SwitchBudget k R R') (z : k ≤ n) : SwitchBudget n R R' := by
  induction h generalizing n with
  | same => exact .same _ _
  | step _ w ih =>
    cases n with
    | zero => omega
    | succ n => exact .step (ih (by omega)) w

theorem SwitchBudget.margins [Nonempty V] (h : SwitchBudget k R R') :
    let p := fun _ : Fin 2 => uniform V
    rowMass p R = rowMass p R' ∧ columnMass p R = columnMass p R' ∧
      Paths.density p R = Paths.density p R' := by
  induction h with
  | same => exact ⟨rfl,rfl,rfl⟩
  | step _ w ih =>
    obtain ⟨a,b,c⟩ := switch_margins w
    exact ⟨ih.1.trans a,ih.2.1.trans b,ih.2.2.trans c⟩

theorem rate_positive (hd : 2 ≤ d) (hp : 0 < P) : 0 < editRate d P :=
  mul_pos (mul_pos (inv_pos.mpr (retained_spec hd).1)
    (by positivity)) (by positivity)

theorem multiple_switch_upper [Nonempty V] (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (fun _ => uniform V) R = P) (s : SwitchBudget k R R') :
    let p := fun _ : Fin 2 => uniform V
    |logTariff d p R - logTariff d p R'| ≤ 2*editRate d P * k / (Fintype.card V:ℝ)^2 := by
  intro p
  induction s with
  | same =>
    have v := rate_positive hd hp
    rw [sub_self,abs_zero]
    positivity
  | @step k R S T g u ih =>
    have y := single_switch_upper hd hp pl (g.margins.2.2.symm.trans e) u
    refine ((abs_sub_le _ (logTariff d p S) _).trans (add_le_add (ih e) y)).trans_eq ?_
    push_cast
    ring
end FormalResearch.Discrete.Paths.Fan
