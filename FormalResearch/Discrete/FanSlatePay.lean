import FormalResearch.Discrete.FanSlateCount

/-!
# Paying for a small peak and a shared bridge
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

def slateT (M : ℕ) := 96 * M * rimK M
def slateBill (a M : ℕ) :=
  max ((2*(M:ℝ))^a * exp 1 * slateT M) (2^a * slateT M * slateT M)
def slateConstant (a M : ℕ) := max (gaugeConstant M) (slateBill a M)

theorem slate_t (m : 2 ≤ M) :
    1 ≤ slateT M ∧ (M:ℝ) ≤ slateT M ∧ 24*rimK M ≤ slateT M := by
  have k := rim_k m
  have j := (slate_cap m).1
  have z := mul_le_mul_of_nonneg_right j (zero_le_one.trans k)
  have h := mul_le_mul_of_nonneg_left k (zero_le_one.trans j)
  unfold slateT
  constructor
  · linarith only [k,z]
  constructor
  · linarith only [j,h]
  linarith only [k,z]

theorem slate_far (r : Slate R v q M a b s y)
    (n : 1 ≤ s) (c : 1 ≤ C)
    (h : (b:ℝ)*(1/2)^a ≤ 4*C*s*(1+log C)) (d : z ≠ y)
    (l : 1+log C < 24*b*(1/2-brushCol R v z)) :
    (1/2)^b ≤ slateT M*q.p y ∧
      M ≤ slateT M*C*(brushCol R v y-1/2) := by
  obtain ⟨p,w,t⟩ := gauge_far b n c h l
  have u := (slate_debt r d).2.1
  have k := zero_lt_one.trans_le (rim_k r.cap)
  have j : 0 < q.p y :=
    pos_of_mul_pos_left (pos_of_mul_pos_right (p.trans_le u) k.le) (sub_nonneg.mpr r.peak)
  constructor
  · have f : brushCol R v y-1/2 ≤ 1 := by
      linarith only [(show brushCol R v y ≤ 1 from v.mass_one _)]
    have x := mul_le_mul_of_nonneg_left f (mul_pos k j).le
    have h := mul_le_mul_of_nonneg_right (slate_t r.cap).2.2 j.le
    linarith only [u,w,x,h]
  have g : 1 ≤ 96*C*rimK M*(brushCol R v y-1/2) := by
    apply le_of_mul_le_mul_left _ j
    linarith only [t,r.rare y r.peak,
      mul_le_mul_of_nonneg_left u (by linarith only [c] : 0 ≤ 96*C)]
  unfold slateT
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) M)]

end FormalResearch.Discrete.Paths.Fan
