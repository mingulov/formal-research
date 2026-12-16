import FormalResearch.Discrete.FanRimSeparate

/-!
# Two thresholds at the critical alphabet
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

/-- P is the threshold for repeating a high column. Q is the
threshold for a support crossing to a high column. -/
def ridgeEdge (R : (Fin 2 → V) → Prop) (v q : Law V) (u P Q τ α : ℝ) :=
  (∃ x y, R (sides x y) ∧ α ≤ v.p x ∧ α*τ ≤ q.p y ∧
    ((u ≤ brushRow R q x ∧ 1/2-τ ≤ brushCol R v y) ∨
      (P ≤ brushRow R q x ∧ 1/2 ≤ brushCol R v y))) ∨
  ∃ (Y X : V → Prop) (y : V), Q ≤ q.mass Y ∧ 1/4 ≤ v.mass X ∧
    (∀ x, X x → permitFibre R Y x) ∧ rimHigh R v q (α*τ) y ∧
    α*τ ≤ v.mass (fun x => X x ∧ R (sides x y))

structure RidgeBarrier (R : (Fin 2 → V) → Prop) (v q : Law V) (M : ℕ)
    (u P Q τ α ε : ℝ) : Prop where
  size : Fintype.card V ≤ M
  pos : 0 < ε
  lo : ε ≤ P
  mid : P+ε ≤ Q
  hi : Q ≤ u
  cap : u ≤ 1/4
  bound : 2*P+((M:ℝ)-2)*Q+ε ≤ 1
  gap : 0 < τ
  small : τ ≤ 1/32
  cost : 0 < α
  err : 128*(M*α) = ε*u
  col : q.av (brushCol R v) = 1/2
  row : v.av (brushRow R q) = 1/2
  deny : ¬ridgeEdge R v q u P Q τ α

theorem ridge_error (r : RidgeBarrier R v q M u P Q τ α ε) :
    (1:ℝ) ≤ M ∧ 0 < M*α ∧ α ≤ M*α ∧ 128*(M*α) ≤ u ∧
    M*(α*τ) ≤ M*α ∧ α*τ ≤ P/2 := by
  let _ : Nonempty V := ⟨v.exists_pos.choose⟩
  have m : (1:ℝ) ≤ M := by exact_mod_cast Fintype.card_pos.trans_le r.size
  have n := mul_pos (zero_lt_one.trans_le m) r.cost
  have k := le_mul_of_one_le_left r.cost.le m
  have j : 128*(M*α) ≤ u := by
    have a : ε ≤ 1 := by linarith only [r.lo,r.mid,r.hi,r.cap,r.pos]
    have b : 0 ≤ u := by linarith only [r.lo,r.mid,r.hi,r.pos]
    linarith only [r.err,mul_le_mul_of_nonneg_right a b]
  have h : τ ≤ 1 := by linarith only [r.small]
  refine ⟨m,n,k,j,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_of_le_one_right n.le h
  linarith only [r.err,k,mul_le_of_le_one_right r.cost.le h,n,
    mul_le_mul_of_nonneg_left r.cap r.pos.le,r.lo]

theorem ridge_cold (r : RidgeBarrier R v q M u P Q τ α ε)
    {x : V} (d : u ≤ brushRow R q x)
    (f : α ≤ v.p x) (h : α*τ ≤ q.p y) (l : R (sides x y)) :
    brushCol R v y < 1/2-τ :=
  lt_of_not_ge fun i => r.deny (.inl ⟨x,y,l,f,h,.inl ⟨d,i⟩⟩)

theorem ridge_pos (r : RidgeBarrier R v q M u P Q τ α ε) :
    0 < u := by linarith only [r.lo,r.mid,r.hi,r.pos]

end FormalResearch.Discrete.Paths.Fan
