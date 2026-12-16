import FormalResearch.Discrete.FanRimCompare

/-!
# One extra letter changes the exponent at fixed density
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

variable {m : ℕ}

def rimSlope (a m : ℕ) := rimConstant a (m+1)*(2*(m:ℝ)^2*a)

/-- The two sides of the one-letter jump, on the very same
pattern. The expensive extra-letter target has full support. -/
theorem rim_jump (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (p : 3 ≤ m) (u : m+1=2^U.card) (e : L=cuspLevel U.card W.card m)
    (d : (2*(m:ℝ)+3)*U.card*log L ≤ J.card) :
    SpreadAt A (m+1) (1/2) (rimSlope U.card m * L) ∧
    ∃ p : Fin 2 → Law (CuspLetter m), (∀ i z, 0 < (p i).p z) ∧
      Paths.density p (cuspRel m)=1/2 ∧
      ∀ C, Atomic A p (cuspRel m) C → L^U.card ≤ (3*m+2)*C := by
  obtain ⟨l,_,b,_⟩ := cusp_level p a r.size e
  refine ⟨?_,cusp_witness r p u l b d⟩
  have g : ((m+1:ℕ):ℝ)*(1/2)^U.card=1 := by rw [u];exact rim_power _
  have h : 1 ≤ rimConstant U.card (m+1) :=
    le_trans (gauge_budget (rim_k (M:=m+1) (by omega)) (le_refl 1)).2.2
      (le_max_left _ _)
  intro V _ size v R f
  refine spread_enlarge (rim_joint r a (by omega) g size v R f) ?_
  rw [rimSlope,mul_assoc]
  exact mul_le_mul_of_nonneg_left (rim_compare p a u (card_pos.mpr r.nonempty) e)
    (zero_le_one.trans h)

end FormalResearch.Discrete.Paths.Fan
