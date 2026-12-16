import FormalResearch.Discrete.FanSaddleTilt

/-!
# Overshooting the price boundary produces a stronger test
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

theorem saddle_trial (v : 2 ≤ a) (e : ε=saddleE a)
    (f : saddleFit m a b d C) (j : D=saddleA a m*C) :
    C < D ∧ 2*C ≤ (ε/16)^a*D := by
  obtain ⟨p,w,_,l⟩ := saddle_small v e rfl
  have c := zero_lt_one.trans_le f.1
  have i : 2*(16/ε)^a*C ≤ D := by
    rw [j,e];exact mul_le_mul_of_nonneg_right (le_max_right _ _) c.le
  have u : 1 ≤ (16/ε)^a := one_le_pow₀ ((one_le_div p).mpr (by linarith only [w,l]))
  constructor
  · linarith only [i,c,mul_le_mul_of_nonneg_right u c.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ (ε/16)^a))
  rw [show (ε/16)^a*(2*(16/ε)^a*C) = 2*((ε/16)^a*(16/ε)^a)*C by ring,
    ← mul_pow,div_mul_div_cancel₀ (by norm_num : (16:ℝ)≠0),div_self p.ne',one_pow,
    mul_one]

theorem saddle_force (v : 2 ≤ a) (e : ε=saddleE a)
    (f : saddleFit m a b d C) (j : D=saddleA a m*C)
    (h : u=(1/2)^a) (t : L=gaugeIndex b) (l : 1 ≤ L)
    (p : 0 < P) (q : P < Q) (w : Q ≤ u)
    (x : D ≤ L^a) (y : D ≤ (u/P)^d) (z : D ≤ L*(u/Q)^d) :
    2*P+m*Q < 1+ε/16 := by
  obtain ⟨n,k,_,a'⟩ := saddle_small v e h
  obtain ⟨r,i⟩ := saddle_trial v e f j
  have c := zero_lt_one.trans_le f.1
  have g := c.trans r
  have up := (p.trans q).trans_le w
  have o := zero_lt_one.trans_le l
  by_contra! s
  have b' : 1 < 2*P+m*Q := by linarith only [n,s]
  have j' := f.2.2 P Q p q (w.trans_eq h) b'
  unfold saddleMix ridgeFloor at j'
  rw [← h,← t] at j'
  have b : (ε/16)^a ≤ ε/16 := by
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ ε/16)
      (by linarith only [k,a']) (show 1 ≤ a by omega)
  have y' : 2*C ≤ D := i.trans (mul_le_of_le_one_left g.le
    (by linarith only [b,k,a']))
  have t' : ε/16 ≤ 2*P+m*Q-1 := by linarith only [s]
  have l' : 2*C ≤ ((2*P+m*Q-1)*L)^a :=
    i.trans ((mul_le_mul_of_nonneg_left x (by positivity)).trans (by
      rw [← mul_pow];exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right t' o.le) a))
  have u' : 2*C ≤ ((2*P+m*Q-1)*L)*(u/Q)^d := by
    rw [mul_assoc]
    exact i.trans (mul_le_mul (b.trans t') z g.le (by linarith only [b',s]))
  linarith only [c,(le_min l' (le_min (y'.trans y) u')).trans j']

end FormalResearch.Discrete.Paths.Fan
