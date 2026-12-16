import FormalResearch.Discrete.FanSaddleExact

/-!
# A closed expression for the finite envelope
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

def mesaBase (m : ℕ) (u x : ℝ) := u*(2+m*x)

def mesaCap (a d : ℕ) (L B T H : ℝ) :=
  min (L^a) (min ((2:ℝ)^d) (min T ((B*H)^a)))

def mesaRise (a : ℕ) (B T : ℝ) := 1+max 0 (log (T/B^a))

def mesaFactor (a b d : ℕ) :=
  let L := gaugeIndex b
  let B := L/d
  let x := B^(1/(d:ℝ))
  let T := mesaBase (2^a-1) ((1/2)^a) x ^ d
  max (gaugeFactor a b d) (mesaCap a d L B T (mesaRise a B T))

/-- The root can be below one when there are many copies. -/
theorem mesa_root (l : 0 < B) (q : 1 ≤ d) :
    0 < B^(1/(d:ℝ)) ∧ (B^(1/(d:ℝ)))^d=B := by
  have p : (0:ℝ) < d := by exact_mod_cast q
  exact ⟨rpow_pos_of_pos l _,by
    rw [← rpow_mul_natCast l.le,one_div,inv_mul_cancel₀ p.ne',rpow_one]⟩

theorem mesa_rise (h : H=mesaRise a B T) (p : 0 < B) (q : 0 < T) :
    1 ≤ H ∧ T ≤ B^a*exp H := by
  have l : 1 ≤ H := by rw [h];exact le_add_of_nonneg_right (le_max_left _ _)
  have j : log (T/B^a) ≤ H := by
    rw [h,mesaRise]
    exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨l,?_⟩
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact (log_le_iff_le_exp (by positivity)).mp j

theorem mesa_unit (u' : u=(1/2)^a) (m' : m+1=2^a) :
    u*(m+1)=1 :=
  u'.symm ▸ cusp_power a m'

theorem mesa_below (p : 0 < u) (e : u*(m+1)=1)
    (q : 2 ≤ x) : mesaBase m u x ≤ x := by
  unfold mesaBase
  linarith only [congrArg (fun t => t*x) e,mul_le_mul_of_nonneg_left q p.le]

theorem mesa_above (p : 0 < u) (e : u*(m+1)=1)
    (q : x ≤ 2) : mesaBase m u x ≤ 2 := by
  unfold mesaBase
  have l : 0 ≤ u*m := by positivity
  linarith only [e,mul_le_mul_of_nonneg_left q l]

end FormalResearch.Discrete.Paths.Fan
