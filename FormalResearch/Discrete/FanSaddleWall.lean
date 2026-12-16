import FormalResearch.Discrete.FanSaddleNecessary

/-!
# A wall allowing a small positive overshoot in the two-price sum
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
variable {u t τ σ ρ ε s x g : ℝ}

/-- We allow a positive overshoot ε/16 in the price inequality.
Unlike the strict upper test, this obstruction need not be empty:
it must instead certify a second, near-critical pair of prices. -/
structure SaddleWall (R : (Fin 2 → V) → Prop) (v q : Law V) (M : ℕ)
    (u P Q τ α ε : ℝ) : Prop where
  size : Fintype.card V ≤ M
  many : 5 ≤ M
  pos : 0 < ε
  lo : ε ≤ P
  mid : P+ε ≤ Q
  hi : Q ≤ u
  cap : u ≤ 1/4
  unit : M*u = 1+u
  bound : 2*P+((M:ℝ)-2)*Q ≤ 1+ε/16
  gap : 0 < τ
  small : τ ≤ 1/32
  cost : 0 < α
  err : 128*(M*α) = ε*u
  col : q.av (brushCol R v) = 1/2
  row : v.av (brushRow R q) = 1/2
  deny : ¬ridgeEdge R v q u P Q τ α

theorem saddle_error (r : SaddleWall R v q M u P Q τ α ε) :
    (1:ℝ) ≤ M ∧ 0 < M*α ∧ α ≤ M*α ∧ 128*(M*α) ≤ u ∧
      128*(M*α) ≤ ε ∧ α*τ ≤ P/2 := by
  have m : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := r.many;omega)
  have n := mul_pos (zero_lt_one.trans_le m) r.cost
  have k := le_mul_of_one_le_left r.cost.le m
  have j := mul_le_mul_of_nonneg_left r.cap r.pos.le
  have g := mul_le_mul_of_nonneg_right (by linarith only [r.pos,r.mid,r.lo,r.hi,r.cap] :
    ε ≤ 1) (by linarith only [r.pos,r.mid,r.lo,r.hi] : 0 ≤ u)
  refine ⟨m,n,k,by linarith only [g,r.err],by linarith only [r.err,j,r.pos],?_⟩
  linarith only [k,r.err,j,r.lo,r.pos,mul_le_mul_of_nonneg_left r.small r.cost.le]

theorem saddle_pos (r : SaddleWall R v q M u P Q τ α ε) :
    0 < u := by linarith only [r.lo,r.mid,r.hi,r.pos]

theorem saddle_macro (r : SaddleWall R v q M u P Q τ α ε) :
    ∃ w, u ≤ brushRow R q w ∧ α ≤ v.p w ∧ M*α < v.p w := by
  obtain ⟨m,_,a,h,_,_⟩ := saddle_error r
  obtain ⟨w,d,k⟩ := cusp_macro r.size (zero_lt_one.trans_le m) r.row (saddle_pos r) r.cap
  have i : M*α < v.p w := by
    apply lt_of_lt_of_le _ k
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) M),
      r.unit,r.cap]
  exact ⟨w,d,a.trans i.le,i⟩

theorem saddle_cold (r : SaddleWall R v q M u P Q τ α ε)
    {x : V} (d : u ≤ brushRow R q x)
    (f : α ≤ v.p x) (h : α*τ ≤ q.p y) (l : R (sides x y)) :
    brushCol R v y < 1/2-τ :=
  lt_of_not_ge fun i => r.deny (.inl ⟨x,y,l,f,h,.inl ⟨d,i⟩⟩)

end FormalResearch.Discrete.Paths.Fan
