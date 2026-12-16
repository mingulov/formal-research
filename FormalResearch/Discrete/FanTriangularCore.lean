import FormalResearch.Discrete.FanTriangularFrame

/-!
# One family of base sizes per probe

The probe is fixed before we choose the score coefficients,
so the cutoffs on alphabet sizes can be made simultaneous.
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


variable {m : ℕ}


theorem score_core {P : ℚ} (m : ℕ) {w : ProbeLaw}
    (hp : 0 < (P:ℝ)) (h : TriTest d P w) :
    ∃ (N : ℕ) (_ : NeZero N),
      ∀ j : ℕ, ∀ [NeZero j], ∀ n k : ℕ, N*j ≤ n → 0 < k → k ≤ n^2 →
      ∀ (v : Mobile m P → ℝ) (c : ℝ), 0 < c → 4*c ≤ |testScore v w| →
        ScoreResponsive (Fin (N*j)) n k v c := by
  obtain ⟨⟨q,τ,u,s,g,rfl⟩,_⟩ := h
  obtain ⟨X,_,_,a,b⟩ := clone_pair (exact_six_rational g s)
  refine ⟨Fintype.card X,inferInstance,?_⟩
  intro j _ n k l f t v c z x
  obtain ⟨u,e⟩ := clone_repeat a b j
  exact score_lift f t (by rwa [Fintype.card_fin]) hp g s e v z x

theorem score_per_test {P : ℚ} (m : ℕ) {w : ProbeLaw}
    (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) (h : TriTest d P w) (t : 0 < c) :
    ∀ᶠ n : ℕ in atTop, FeasibleCount n P →
      ∀ k : ℕ, 0 < k → k ≤ n^2 → ∀ v : Mobile m P → ℝ, scoreSize v = 1 →
        4*c ≤ |testScore v w| → ScoreWitness n k v c := by
  obtain ⟨N,z,a⟩ := score_core m hp h
  obtain ⟨p,b⟩ := exists_nat_gt ((1:ℝ)/P)
  obtain ⟨j,l⟩ := exists_nat_gt (scoreRate m P * (2*N) / c)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop p,eventually_ge_atTop j]
    with n x y u
  intro r k g f v e o
  have t₀ := NeZero.pos N
  have : NeZero (n/N) := ⟨(Nat.div_pos x t₀).ne'⟩
  have t₁ := Nat.div_add_mod n N
  have t₂ : (0:ℝ) < n := Nat.cast_pos.mpr (t₀.trans_le x)
  have s : 1 ≤ (P:ℝ)*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (b.le.trans (Nat.cast_le.mpr y))
  have p := (div_lt_iff₀ t).mp (l.trans_le (Nat.cast_le.mpr u))
  have q : scoreRate m P * (2*((Fintype.card (Fin (n%N)):ℝ) / n)) ≤ c := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ t₂,Fintype.card_fin,mul_comm c]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.mod_lt n t₀).le) (by norm_num)) (scoreRate_nn m hp)).trans p.le
  exact score_transfer (X:=Fin (N*(n/N))) (Y:=Fin (n%N)) hp pl r
    (by simpa only [Fintype.card_sum,Fintype.card_fin]) s q e t.le
      (a (n/N) n k (by omega) g f v c t o)
end FormalResearch.Discrete.Paths.Fan
