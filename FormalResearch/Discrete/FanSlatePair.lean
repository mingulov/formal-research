import FormalResearch.Discrete.FanSlateSetup

/-!
# Pair size forces every other column above average weight
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

/-- Under the critical size constraint any two labels cover the
whole price of the repeated block if no label does so alone. -/
theorem slate_pair (size : Fintype.card V ≤ M)
    (p : 0 < Q) (b : (M:ℝ)*Q=1+Q)
    (l : ∀ z, q.p z < Q) (w : y ≠ z) : Q ≤ q.p y + q.p z := by
  have t (i : V) (_ : i ∈ (univ : Finset V)) :
      q.p i ≤ Q + (q.p y-Q)*(if i=y then 1 else 0) +
        (q.p z-Q)*(if i=z then 1 else 0) := by
    by_cases a : i=y
    · subst i
      rw [if_pos rfl,if_neg w]
      linarith
    rw [if_neg a]
    by_cases b : i=z
    · subst i
      rw [if_pos rfl]
      linarith
    rw [if_neg b]
    linarith only [l i]
  have h := sum_le_sum t
  rw [q.total,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at h
  simp only [sum_ite_eq',mem_univ,if_true] at h
  have n : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast size
  linarith only [h,b,mul_le_mul_of_nonneg_right n
    p.le]

theorem slate_weight (r : Slate R v q M a b s y) (d : z ≠ y) :
    1 ≤ M*q.p z := by
  have h := slate_pair r.size (by positivity) r.unit r.low d
  obtain ⟨_,m,_,_⟩ := slate_cap r.cap
  have j := slate_tiny r r.peak
  have e : (M:ℝ)-1=(M-1:ℕ) := by
    rw [Nat.cast_sub (show 1 ≤ M by have := r.cap;omega),Nat.cast_one]
  have k : (M:ℝ) * ((M-1:ℕ):ℝ) * q.p y ≤ 1 := by
    unfold rimK at j;linarith only [j]
  have o : ((M-1:ℕ):ℝ)*(1/2)^a=1 := by
    rw [← e];linarith only [r.unit]
  have l : M*q.p y ≤ (1/2)^a := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (slate_cap r.cap).2.2.1)
    linarith only [k,o]
  linarith only [l,r.unit,mul_le_mul_of_nonneg_left h m.le]

theorem slate_unique (r : Slate R v q M a b s y) (d : z ≠ y) :
    brushCol R v z < 1/2 := by
  by_contra! n
  have w := mul_le_mul_of_nonneg_right (slate_cap r.cap).2.2.2 (q.nn z)
  linarith only [w,slate_tiny r n,slate_weight r d]

end FormalResearch.Discrete.Paths.Fan
