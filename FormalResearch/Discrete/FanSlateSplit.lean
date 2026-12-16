import FormalResearch.Discrete.FanSlateMain

/-!
# A finite sparse-copy cutoff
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

theorem slate_scale (k : 1 ≤ d) (n : 1 ≤ s) (c : gaugeFactor a b d=s^d) :
    gaugeFactor a b d*s=gaugeIndex (gaugeLoad a b) := by
  have l : 1 ≤ gaugeLoad a b := le_max_left _ _
  obtain ⟨x,h,e,f,_⟩ := gauge_split k (gauge_index l).1
  have t := (pow_left_inj₀ (zero_le_one.trans n) (zero_le_one.trans h)
    (show d ≠ 0 by omega)).mp (c.symm.trans e)
  rw [c,t,f]

theorem slate_split (a b : ℕ) (k : 1 ≤ d)
    (w : (4*rimK M)^(d+1) ≤ gaugeIndex (gaugeLoad a b)) :
    ∃ s, 1 ≤ s ∧ gaugeFactor a b d=s^d ∧
      (b:ℝ)*(1/2)^a ≤ 4*gaugeFactor a b d*s*(1+log (gaugeFactor a b d)) ∧
      4*rimK M ≤ s := by
  obtain ⟨s,n,c,l⟩ := gauge_enough a b k
  refine ⟨s,n,c,l,?_⟩
  have v := slate_scale k n c
  rw [← v,c,← pow_succ] at w
  by_contra! h
  exact w.not_gt (pow_lt_pow_left₀ h (zero_le_one.trans n) (by omega))

theorem slate_unit (a : ℕ) :
    ((2^a+1:ℕ):ℝ)*(1/2)^a=1+(1/2)^a := by
  push_cast
  rw [add_mul,← mul_pow]
  norm_num

def slateSparse (a b d : ℕ) :=
  (4*rimK (2^a+1))^(d+1) ≤ gaugeIndex (gaugeLoad a b)

end FormalResearch.Discrete.Paths.Fan
