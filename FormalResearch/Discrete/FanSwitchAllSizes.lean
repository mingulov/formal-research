import FormalResearch.Discrete.FanPadTransfer

/-!
# A quadratic scale at every sufficiently large feasible size

The lower constant depends only on density and arity, not
on the alphabet size or the number of switches.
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


theorem all_sizes_switch {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1)
    (f : ¬FullMixed d P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 → SwitchWitness d n k P c := by
  obtain ⟨N,z,c,t,h⟩ := robust_switch hd hp pl f
  obtain ⟨m,a⟩ := exists_nat_gt ((1:ℝ)/P)
  obtain ⟨v,j⟩ := exists_nat_gt (editRate d P * (2*N) / c)
  refine ⟨c,t,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop m,eventually_ge_atTop v]
    with n x y u
  intro b k w g
  have l := NeZero.pos N
  have : NeZero (n/N) := ⟨(Nat.div_pos x l).ne'⟩
  have r := Nat.div_add_mod n N
  have e : (0:ℝ) < n := Nat.cast_pos.mpr (l.trans_le x)
  have s : 1 ≤ (P:ℝ)*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (a.le.trans (Nat.cast_le.mpr y))
  have p := (div_lt_iff₀ t).mp (j.trans_le (Nat.cast_le.mpr u))
  have q : editRate d P * (2*((Fintype.card (Fin (n%N)):ℝ) / n)) ≤ c := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ e,Fintype.card_fin,mul_comm c]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.mod_lt n l).le) (by norm_num)) (rate_positive hd hp).le).trans p.le
  exact pad_transfer (X:=Fin (N*(n/N))) (Y:=Fin (n%N)) hd hp pl b
    (by simpa only [Fintype.card_sum,Fintype.card_fin]) s q t.le
      (h (n/N) n k (by omega) w g)
end FormalResearch.Discrete.Paths.Fan
