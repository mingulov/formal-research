import FormalResearch.Discrete.FanCliffLimits

/-!
# Tilting the test prices by a proposed exponent
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

def cliffSlope (a : ℕ) (c : ℝ) :=
  c*log (((1/2:ℝ)^a)*(2+((2^a-1:ℕ):ℝ)*exp (1/c)))

def cliffExponent (a : ℕ) (c : ℝ) :=
  min (a:ℝ) (max 1 (cliffSlope a c))

theorem cliff_choice (a : ℕ) (p : 0 < c) (t : 1 < s) :
    ∃ P Q : ℝ, 0 < P ∧ P < Q ∧ Q ≤ (1/2)^a ∧
      c*log ((1/2)^a/P)=s ∧ 1+c*log ((1/2)^a/Q)=s ∧
      (cliffSlope a c < s → 2*P+((2^a-1:ℕ):ℝ)*Q < 1) ∧
      (s < cliffSlope a c → 1 < 2*P+((2^a-1:ℕ):ℝ)*Q) := by
  let u : ℝ := (1/2)^a
  let m : ℝ := ((2^a-1:ℕ):ℝ)
  let P := u/exp (s/c)
  let Q := u/exp ((s-1)/c)
  have n : 0 < u := by unfold u;positivity
  have j : 0 ≤ m := by unfold m;positivity
  have x : 0 < P := by unfold P;positivity
  have q : P < Q := div_lt_div_of_pos_left n (exp_pos _)
    (exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) p))
  have h : Q ≤ u := div_le_self n.le (one_le_exp_iff.mpr (div_nonneg (sub_pos.mpr t).le p.le))
  have r : c*log (u/P)=s := by
    rw [show u/P=exp (s/c) by unfold P;field_simp,log_exp]
    field_simp
  have w : 1+c*log (u/Q)=s := by
    rw [show u/Q=exp ((s-1)/c) by unfold Q;field_simp,log_exp]
    field_simp
    ring
  have k : 2*P+m*Q=exp ((cliffSlope a c-s)/c) := by
    rw [sub_div,exp_sub,cliffSlope,mul_div_cancel_left₀ _ p.ne',
      exp_log (by positivity)]
    change 2*P+m*Q=u*(2+m*exp (1/c))/exp (s/c)
    unfold P Q
    rw [sub_div,exp_sub]
    field_simp
  refine ⟨P,Q,x,q,h,r,w,?_,?_⟩
  · intro l
    rw [k]
    exact exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr l) p)
  intro l
  rw [k]
  exact one_lt_exp_iff.mpr (div_pos (sub_pos.mpr l) p)

end FormalResearch.Discrete.Paths.Fan
