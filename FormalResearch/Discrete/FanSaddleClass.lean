import FormalResearch.Discrete.FanSlateLimit

/-!
# A continuous price envelope with no singular gap constant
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

/-- A price comparison that does not lose uniformity as test
prices approach the threshold. All powers are natural powers. -/
def saddleMix (m a d : ℕ) (L P Q : ℝ) :=
  ridgeFloor ((1/2)^a) P Q ((2*P+m*Q-1)*L) a d

def saddleFit (m a b d : ℕ) (C : ℝ) :=
  1 ≤ C ∧ gaugeFactor a b d ≤ C ∧
    ∀ P Q : ℝ, 0 < P → P < Q → Q ≤ (1/2)^a → 1 < 2*P+m*Q →
      saddleMix m a d (gaugeIndex b) P Q ≤ C

def saddleLoss (a m : ℕ) := max 16 (ridgeLax m a a)

theorem saddle_gap (t : 0 < a) (l : 1 ≤ L)
    (p : 0 < P) (q : 1/2 > P) (b : 1 < 2*P+m*Q)
    (d : D=ridgeWidth a m P Q) (v : P+m*Q < 1)
    (e : g=2*P+m*Q-1) :
    0 < D ∧ 0 < g ∧ g ≤ 1 ∧ D*g=a*(1-2*P) ∧ 0 < g*L ∧ g*L ≤ L ∧
      0 < D*g ∧ D*g ≤ a := by
  have gp : 0 < g := by linarith only [e,b]
  have h : g ≤ 1 := by linarith only [e,v,q]
  have a' : (0:ℝ) < a := by exact_mod_cast t
  have lp := zero_lt_one.trans_le l
  have n : D*g=a*(1-2*P) := by
    rw [d,ridgeWidth,e,div_mul_cancel₀ _ (sub_pos.mpr b).ne']
  have j : 0 < D*g := by rw [n];exact mul_pos a' (by linarith only [q])
  refine ⟨pos_of_mul_pos_left j gp.le,gp,h,n,mul_pos gp lp,
    mul_le_of_le_one_left lp.le h,j,?_⟩
  linarith only [n,mul_pos a' p]

theorem saddle_loss (p : 0 < D) (v : D ≤ a) :
    ridgeLoss m a D ≤ saddleLoss a m := by
  refine le_trans (b:=ridgeLoss m a a) ?_ ((le_max_left _ _).trans (le_max_right _ _))
  unfold ridgeLoss
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le v a) (by positivity))

end FormalResearch.Discrete.Paths.Fan
