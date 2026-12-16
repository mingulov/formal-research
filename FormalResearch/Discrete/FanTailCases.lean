import FormalResearch.Discrete.FanTailRegular

/-!
# Two ways to miss the extremal shape

Either at least two rows survive, or all low rows miss
at least two columns. Outside those cases the degree data
alone force the extremal profile.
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


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem surviving_count [Nonempty V] (R : (Fin 2 → V) → Prop) (P : ℝ) :
    (Fintype.card V:ℝ) * surviving (uniformPair V) R P =
      (Fintype.card {i // P ≤ rowMass (uniformPair V) R i}:ℝ) := by
  rw [surviving_event]
  change _ * (uniform V).mass _ = _
  rw [mass_uniform,mul_div_cancel₀ _ (by positivity)]

theorem width_cases [Nonempty V] (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) :
    let n := (Fintype.card V:ℝ)
    widthRegular (uniformPair V) R n ∨
    2 ≤ n*surviving (uniformPair V) R P ∨ P ≤ (n-1)/n := by
  intro n
  by_cases u : 2 ≤ n*surviving (uniformPair V) R P
  · exact Or.inr (Or.inl u)
  by_cases w : P ≤ (n-1)/n
  · exact Or.inr (Or.inr w)
  left
  have v : 0 < n := by unfold n; positivity
  have s : 1 ≤ n*surviving (uniformPair V) R P := width_count e
  have a : surviving (uniformPair V) R P = 1/n := by
    have z := surviving_count R P
    change n*_ = _ at z
    rw [z] at s u
    norm_cast at s u
    rw [eq_div_iff v.ne',mul_comm,z]
    exact_mod_cast (show Fintype.card {i // P ≤ rowMass (uniformPair V) R i} = 1 by omega)
  have f : P ≤ widthP n := by
    have t := width_density hp pl e
    rw [a,← mul_div_assoc,mul_one] at t
    exact t
  have g : widthP n ≤ P := by
    let m := Fintype.card V
    have t := (uniform_count R).trans (by rw [e] : Paths.density (uniformPair V) R * n^2 = P*n^2)
    have y : m*(m-1) < (occupied R).card := by
      apply (Nat.cast_lt (α:=ℝ)).mp
      rw [t,Nat.cast_mul,Nat.cast_sub (Fintype.card_pos (α:=V)),Nat.cast_one]
      have r := (div_lt_iff₀ v).mp (lt_of_not_ge w)
      change n * (n - 1) < P * n^2
      linarith only [mul_lt_mul_of_pos_left r v]
    have k : n*(n-1)+1 ≤ P*n^2 := by
      rw [← t]
      have b : ((m*(m-1)+1:ℕ):ℝ) ≤ (occupied R).card := by exact_mod_cast y
      rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Fintype.card_pos (α:=V)),Nat.cast_one] at b
    unfold widthP widthTop
    field_simp
    linarith only [k]
  exact ⟨e.trans (le_antisymm f g),by rwa [le_antisymm g f]⟩
end FormalResearch.Discrete.Paths.Fan
