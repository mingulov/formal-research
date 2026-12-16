import FormalResearch.Discrete.FanCuspLoss

/-!
# Pricing supported edges with two rows of tolerances
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

/-- A macro row can afford a small deficit at the long column.
An ordinary row can be as light as η when there is no deficit. -/
def cuspEdge (R : (Fin 2 → V) → Prop) (v q : Law V) (M : ℕ) (u τ η ρ : ℝ) :=
  ∃ x y, R (sides x y) ∧ u ≤ brushRow R q x ∧ ρ ≤ q.p y ∧
    ((1/(4*M) ≤ v.p x ∧ 1/2-τ ≤ brushCol R v y) ∨
      (η ≤ v.p x ∧ 1/2 ≤ brushCol R v y))

structure CuspBarrier (R : (Fin 2 → V) → Prop) (v q : Law V) (B : Finset V)
    (w : V) (u τ δ : ℝ) (T : V → Prop) : Prop where
  pos : 0 < u
  cap : u ≤ 1/4
  gap : 0 < τ
  small : τ ≤ 1/4
  err : 100*δ = u^2*τ
  rare : q.mass T ≤ δ*τ
  col : q.av (brushCol R v) = 1/2
  row : v.av (brushRow R q) = 1/2
  good : w ∉ B
  bulk : u ≤ brushRow R q w
  bad : ∀ x ∈ B, brushRow R q x < u
  cold : ∀ y, ¬T y → R (sides w y) → brushCol R v y ≤ 1/2-τ
  high : ∀ y, ¬T y → 1/2 ≤ brushCol R v y →
    brushCol R v y ≤ tollSlice R v B y + δ

theorem cusp_rare (size : Fintype.card V ≤ M) (q : Law V) (n : 0 ≤ x) :
    q.mass (fun y => q.p y < x) ≤ M*x := by
  rcases (q.mass_nonneg (fun y => q.p y < x)).eq_or_lt with h|h
  · rw [← h]
    positivity
  obtain ⟨y,t,b⟩ := spread_max size h
  exact b.trans (mul_le_mul_of_nonneg_left t.le (by positivity))

theorem cusp_macro (size : Fintype.card V ≤ M) (m : (0:ℝ) < M)
    (e : v.av (brushRow R q) = 1/2) (p : 0 < u) (l : u ≤ 1/4) :
    ∃ w, u ≤ brushRow R q w ∧ 1/(4*M) ≤ v.p w := by
  let G := fun x => u ≤ brushRow R q x
  have h : v.av (brushRow R q) ≤ v.av (fun x => u + if G x then 1 else 0) := by
    apply v.av_le
    intro x
    by_cases f : G x
    · rw [if_pos f]
      exact (Law.mass_one _ _).trans (le_add_of_nonneg_left p.le)
    rw [if_neg f,add_zero]
    exact (lt_of_not_ge f).le
  rw [e,Law.av_add,Law.av_const] at h
  change 1/2 ≤ u + v.mass G at h
  obtain ⟨x,t,b⟩ := spread_max (X:=G) (q:=v) size (by linarith only [h,l])
  refine ⟨x,t,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [b,h,l]

end FormalResearch.Discrete.Paths.Fan
