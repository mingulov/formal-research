import FormalResearch.Discrete.FanSlatePay

/-!
# One affordable high or nearly high crossing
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

theorem slate_macro (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (m : 2 ≤ M) (c : 1 ≤ C) {x : V}
    (g : R (sides x y)) (j : (1/2)^U.card ≤ brushRow R (p 0) x)
    (l : 1/(4*M) ≤ (p 1).p x)
    (w : (1/2)^W.card ≤ slateT M*(p 0).p y)
    (h : 1/2 ≤ brushCol R (p 1) y ∨
      (1/2-brushCol R (p 1) y ≤ 1/4 ∧ 24*W.card*(1/2-brushCol R (p 1) y) ≤ 1+log C)) :
    Spread A p R (slateBill U.card M*C) := by
  have k := (slate_cap m).1
  have t := (slate_t m).1
  have mp := (slate_cap m).2.1
  have a : 1/2 ≤ 2*M*(p 1).p x := by
    linarith only [(div_le_iff₀ (by positivity)).mp l]
  have b : ∃ s : ℝ, 1 ≤ s ∧ 1/2 ≤ s*brushCol R (p 1) y ∧ s^W.card ≤ exp 1*C := by
    rcases le_or_gt (1/2) (brushCol R (p 1) y) with f|f
    · refine ⟨1,le_rfl,by rwa [one_mul],?_⟩
      rw [one_pow]
      exact one_le_mul_of_one_le_of_one_le (spread_exp (by norm_num)) c
    obtain ⟨l,g⟩ := h.resolve_left f.not_ge
    have d := sub_pos.mpr f
    obtain ⟨b,j'⟩ := cusp_exp (a:=1) d l c (b:=W.card)
      (by rw [Nat.cast_one,one_mul];linarith only [g,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) d.le])
      (y:=brushCol R (p 1) y) (by linarith)
    rw [Nat.cast_one,pow_one] at j'
    exact ⟨_,spread_exp (by positivity),b,j'⟩
  obtain ⟨s,n,b,q⟩ := b
  refine spread_enlarge (cusp_charge r e g j (z:=2*M) (by linarith only [k]) n t a b w)
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans c)))
  have tp := zero_lt_one.trans_le t
  linarith only [mul_le_mul_of_nonneg_left q
    (by positivity : 0 ≤ (2*(M:ℝ))^U.card*slateT M)]

end FormalResearch.Discrete.Paths.Fan
