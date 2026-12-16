import FormalResearch.Discrete.FanRimImpossible

/-!
# The macro and crossing samplers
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

theorem rim_edge (e : Paths.density p R = 1/2)
    (size : Fintype.card V ≤ M) (n : 0 < u) (l : u ≤ 1/4) (m : M*u ≤ 1)
    (j : 0 < τ) (t : τ ≤ 1/32) (a : 0 < α) (k : 128*(M*α)=u^2) :
    rimEdge R (p 1) (p 0) u τ α := by
  by_contra z
  obtain ⟨f,g⟩ := brush_means p R
  exact rim_impossible ⟨size,n,l,m,j,t,a,k,g.trans e,f.trans e,z⟩

def rimBudget (a : ℕ) (x t : ℝ) := max (x^a*exp 1*t) (2^a*t*t)

theorem rim_pay (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (h : rimEdge R (p 1) (p 0) ((1/2)^U.card) τ α)
    (cp : 1 ≤ C) (o : 0 < τ) (l : τ ≤ 1/32)
    (n : 1 ≤ x) (k : 1 ≤ t) (a : 1/2 ≤ x*α)
    (b : (1/2)^W.card ≤ t*(α*τ)) (c : 1/2 ≤ t*C*(α*τ))
    (w : 4*W.card*τ ≤ 1+log C) :
    Spread A p R (rimBudget U.card x t*C) := by
  have tp := zero_lt_one.trans_le k
  have xp := zero_lt_one.trans_le n
  have pp := zero_lt_one.trans_le cp
  rcases h with ⟨v,y,f,g,q,h,u⟩|⟨z,y,q,l,⟨h,i⟩,v⟩
  · obtain ⟨s,d⟩ := cusp_exp (a:=1) o (by linarith only [l]) cp
      (by simpa using w) u
    rw [Nat.cast_one,pow_one] at d
    refine spread_enlarge (cusp_charge r e f g n (spread_exp (by positivity)) k
      (a.trans (mul_le_mul_of_nonneg_left q xp.le)) s
      (b.trans (mul_le_mul_of_nonneg_left h tp.le))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) pp.le)
    linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ x^U.card*t)]
  have m : 1 ≤ t*C := one_le_mul_of_one_le_of_one_le k cp
  unfold rimLarge at q
  rw [← Law.mass_single] at q h
  have f := spread_rectangle r (by norm_num) e (by norm_num : (1:ℝ) ≤ 2)
    (le_refl 1) m (le_refl 1) k
    (X:=fun w => R (sides w z)) (Z:=fun w => R (sides w y))
    (Y:=fun w => w=z) (H:=fun w => w=y)
    (S':=fun w => R (sides w z) ∧ R (sides w y))
    (by change 1/2 ≤ 2*brushCol R (p 1) z;linarith only [l])
    (by rw [one_mul];exact i)
    (c.trans (mul_le_mul_of_nonneg_left v (by positivity)))
    (by rw [one_mul];exact q) (b.trans (mul_le_mul_of_nonneg_left h tp.le))
    (fun _ w => w) (fun _ _ _ _ w d => d.symm ▸ w) (fun _ _ _ _ w d => d.symm ▸ w)
  refine spread_enlarge f (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pp.le))
  rw [one_pow,one_pow,mul_one,one_mul]
  exact le_of_eq (by ring)

end FormalResearch.Discrete.Paths.Fan
