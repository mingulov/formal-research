import FormalResearch.Discrete.FanCuspExact

/-!
# Two ways to charge the common site only once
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

def rimLarge (q : Law V) (u : ℝ) (z : V) := u ≤ q.p z
def rimHigh (R : (Fin 2 → V) → Prop) (v q : Law V) (ρ : ℝ) (y : V) :=
  ρ ≤ q.p y ∧ 1/2 ≤ brushCol R v y
def rimLive (R : (Fin 2 → V) → Prop) (v q : Law V) (ρ : ℝ) (x : V) :=
  ∃ y, rimHigh R v q ρ y ∧ R (sides x y)

/-- Two different ways to pay linear cost. -/
def rimEdge (R : (Fin 2 → V) → Prop) (v q : Law V) (u τ α : ℝ) :=
  (∃ x y, R (sides x y) ∧ u ≤ brushRow R q x ∧ α ≤ v.p x ∧
    α*τ ≤ q.p y ∧ 1/2-τ ≤ brushCol R v y) ∨
  ∃ z y, rimLarge q u z ∧ 1/4 ≤ brushCol R v z ∧ rimHigh R v q (α*τ) y ∧
    α*τ ≤ v.mass (fun x => R (sides x z) ∧ R (sides x y))

structure RimBarrier (R : (Fin 2 → V) → Prop) (v q : Law V) (M : ℕ)
    (u τ α : ℝ) : Prop where
  size : Fintype.card V ≤ M
  pos : 0 < u
  cap : u ≤ 1/4
  side : M*u ≤ 1
  gap : 0 < τ
  small : τ ≤ 1/32
  cost : 0 < α
  err : 128*(M*α) = u^2
  col : q.av (brushCol R v) = 1/2
  row : v.av (brushRow R q) = 1/2
  deny : ¬rimEdge R v q u τ α

theorem rim_error (r : RimBarrier R v q M u τ α) :
    (1:ℝ) ≤ M ∧ 0 < M*α ∧ α ≤ M*α ∧ 128*(M*α) ≤ u ∧
    M*(α*τ) ≤ M*α ∧ α*τ ≤ u/2 := by
  let _ : Nonempty V := ⟨v.exists_pos.choose⟩
  have m : (1:ℝ) ≤ M := by exact_mod_cast Fintype.card_pos.trans_le r.size
  have n := mul_pos (zero_lt_one.trans_le m) r.cost
  have k := le_mul_of_one_le_left r.cost.le m
  have j : 128*(M*α) ≤ u := by
    linarith only [r.err,mul_le_mul_of_nonneg_right r.cap r.pos.le,r.pos]
  have h : τ ≤ 1 := by linarith only [r.small]
  refine ⟨m,n,k,j,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_of_le_one_right n.le h
  linarith only [j,k,mul_le_of_le_one_right r.cost.le h,n]

theorem rim_cold (r : RimBarrier R v q M u τ α) {x : V} (d : u ≤ brushRow R q x)
    (f : α ≤ v.p x) (h : α*τ ≤ q.p y) (l : R (sides x y)) :
    brushCol R v y < 1/2-τ :=
  lt_of_not_ge fun i => r.deny (.inl ⟨x,y,l,d,f,h,i⟩)

end FormalResearch.Discrete.Paths.Fan
