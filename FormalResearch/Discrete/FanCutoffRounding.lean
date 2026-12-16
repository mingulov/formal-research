import FormalResearch.Discrete.FanCutoffScale

/-!
# Rounding a single excess cell leaves room for at most two
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

/-! ### Rigidity of the only near-half candidate with a three-entry row bound -/
section Parity

theorem cut_factor (x y z v : ℕ) (f : x ≤ y) (g : v ≤ z) :
    x*z+y*v ≤ y*z+x*v := by
  have d := Nat.mul_le_mul_left x g
  have h := Nat.mul_le_mul_left y g
  have b := Nat.mul_le_mul_right (z-v) f
  rw [Nat.mul_sub,Nat.mul_sub] at b
  omega

theorem cut_columns (h : CutGrid n e l s k t) : e+n ≤ n*k+t := by
  have v := cut_factor (l+1) k n t h.many h.right
  linarith only [cut_A h,v]

theorem cut_parity (g : 12 ≤ n) (v : n*n < 2*e)
    (h : CutGrid n e l 3 k t) :
    2*k = n+2 ∧ t=1 ∧ 2*e=n*n+2 := by
  have w : n*3 < e := by linarith only [v,Nat.mul_le_mul_left n g,g]
  have r := cut_columns h
  have a : n < 2*k := by
    by_contra! b
    linarith only [Nat.mul_le_mul_left n b,h.right,r,v]
  have d : 2*k ≤ n+2 := by
    by_contra! b
    have z := cut_factor (n+3) (2*k) n 4 (by omega) (by omega)
    linarith only [z,cut_B_relax h w le_rfl h.high,g,v]
  have m : 2*k = n+2 := by
    by_contra! b
    have z : 2*k=n+1 := by omega
    have i : 3 ≤ t := by linarith only [r,v,g,congrArg (fun i => n*i) z]
    linarith only [cut_B_relax h w le_rfl i,g,v,z,congrArg (fun i => n*i) z]
  have t1 : t=1 := by
    by_contra! b
    have i : 2 ≤ t := by have := h.high; omega
    linarith only [cut_B_relax h w le_rfl i,g,v,m,congrArg (fun i => n*i) m]
  refine ⟨m,t1,?_⟩
  have o : n=2*(k-1) := by omega
  have c : n*n = 2*(2*((k-1)*(k-1))) := by rw [o];ring
  have p : 2*e ≤ n*n+2 := by linarith only [r,t1,congrArg (fun i => n*i) m]
  omega

theorem cut_two (g : 12 ≤ n) (v : n*n < 2*e)
    (h : CutGrid n e l 2 k t) (m : 2*k=n+2) : False := by
  have w : n*2 < e := by linarith only [v,Nat.mul_le_mul_left n g,g]
  linarith only [cut_B_relax h w le_rfl h.high,v,g,m,congrArg (fun i => n*i) m]

end Parity

/-! ### Rounding a single excess cell leaves room for at most two -/
section Rounding

theorem cut_even (d : 2*k = n+2) (g : n < 3*2^a) (v : 1 ≤ a) :
    ∃ j : ℕ, j ≤ a ∧ 2*j ≤ n ∧ n+2 ≤ 3*2^j := by
  refine ⟨min a (k-1),min_le_left _ _,by omega,?_⟩
  rcases le_total a (k-1) with m|m
  · rw [min_eq_left m]
    have t : 2^a = 2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel v]
    omega
  rw [min_eq_right m]
  have f := Nat.lt_two_pow_self (n:=k-1)
  omega

theorem cut_round (w : 12 ≤ n) (d : 2*k=n+2) (g : n < 3*2^a) (v : 1 ≤ a)
    (hp : 0 < P) (pl : P ≤ 1) (q : 2*P = 1+2/(n:ℝ)^2) :
    (n:ℝ)*P^a ≤ 3 := by
  obtain ⟨j,f,r,b⟩ := cut_even d g v
  have t : (12:ℝ) ≤ n := by exact_mod_cast w
  have p : (0:ℝ) < n := by linarith only [t]
  have u : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one p).mpr (by linarith only [t]))
  have i : (j:ℝ)*(2/(n:ℝ)^2) ≤ 1/(n:ℝ) := by
    field_simp
    linarith only [show 2*(j:ℝ) ≤ n by exact_mod_cast r]
  have z : (2*P)^j ≤ 1+2/(n:ℝ) := by
    rw [q]
    apply le_of_mul_le_mul_right _ u
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left i (1:ℝ)) (by positivity)
      _ ≤ 1 := cut_bernoulli _ _ (by positivity)
      _ ≤ _ := by field_simp;linarith only [t]
  have l := mul_le_mul_of_nonneg_left z p.le
  rw [mul_pow,mul_add,mul_one,mul_div_cancel₀ _ p.ne'] at l
  have b' : (n:ℝ)+2 ≤ 3*2^j := by exact_mod_cast b
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le pl f) p.le) ?_
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^j)
  linarith only [l,b']

end Rounding

end FormalResearch.Discrete.Paths.Fan
