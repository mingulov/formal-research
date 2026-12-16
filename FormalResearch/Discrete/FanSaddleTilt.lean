import FormalResearch.Discrete.FanSaddleLoad

/-!
# Balancing both prices exactly at a finite trial cost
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

theorem saddle_root (l : 1 ≤ L) (d' : 1 ≤ d) :
    ∃ x : ℝ, 1 ≤ x ∧ x^d=L := by
  have p : (0:ℝ) < d := by exact_mod_cast d'
  refine ⟨L^(1/(d:ℝ)),one_le_rpow l (by positivity),?_⟩
  rw [← rpow_mul_natCast (zero_le_one.trans l),one_div,inv_mul_cancel₀ p.ne',rpow_one]

theorem saddle_tilt (up : 0 < u) (l : 1 ≤ L) (c : L ≤ D) (d' : 1 ≤ d) :
    ∃ P Q : ℝ, 0 < P ∧ P ≤ Q ∧ Q ≤ u ∧
      (u/P)^d=D ∧ L*(u/Q)^d=D ∧ (Q/P)^d=L := by
  have lp := zero_lt_one.trans_le l
  obtain ⟨x,n,t⟩ := saddle_root l d'
  obtain ⟨s,m,h⟩ := saddle_root ((one_le_div lp).mpr c) d'
  have y := zero_lt_one.trans_le n
  have z := zero_lt_one.trans_le m
  refine ⟨u/(x*s),u/s,by positivity,
    div_le_div_of_nonneg_left up.le z (le_mul_of_one_le_left z.le n),
    div_le_self up.le m,?_,?_,?_⟩
  · rw [show u/(u/(x*s))=x*s by field_simp,mul_pow,t,h]
    field_simp
  · rw [show u/(u/s)=s by field_simp,h]
    field_simp
  rw [show u/s/(u/(x*s))=x by field_simp,t]

def saddleE (a : ℕ) := ((1/2:ℝ)^a)^2/(32*a)
def saddleA (a m : ℕ) :=
  max (4*(m+1)*rimK (m+2)) (2*(16/saddleE a)^a)

theorem saddle_small (v : 2 ≤ a) (e : ε=saddleE a)
    (p : u=(1/2)^a) :
    0 < ε ∧ ε ≤ u/4 ∧ 32*a*ε=u^2 ∧ u ≤ 1/4 := by
  have n : (2:ℝ) ≤ a := by exact_mod_cast v
  have ap : (0:ℝ) < a := by linarith only [n]
  have up : 0 < u := by rw [p];positivity
  have k : u ≤ 1/4 := by
    have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) v
    norm_num at t
    exact p.le.trans t
  have q : ε=u^2/(32*a) := by rw [p,e];rfl
  rw [q]
  refine ⟨by positivity,?_,by field_simp,k⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left n up.le,
    mul_le_mul_of_nonneg_left k up.le,up]

end FormalResearch.Discrete.Paths.Fan
