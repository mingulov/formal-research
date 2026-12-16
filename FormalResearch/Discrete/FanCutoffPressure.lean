import FormalResearch.Discrete.FanCutoffDecision

/-!
# A square completion freezes the integer cut
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

/-- Rounding rigidity. If the scaled linear budget fails by even
one, its loss is at least n. The greatest possible compensation is
(s+1)^2, from completing a square. -/
theorem cut_pressure (v : n*l < e) (g : n ≤ 2*l+1)
    (b : (s+1)^2 ≤ n) (h : CutGrid n e l s k t) :
    2*k+2*l+t ≤ s+2*n := by
  by_contra! p
  let E : ℤ := 2*k-(n:ℤ)
  let D : ℤ := 2*k+2*l+(t:ℤ)-s-2*n
  have u : (0:ℤ) ≤ E := by unfold E;have := h.many;omega
  have i : (0:ℤ) ≤ n-E := by unfold E;have := h.left;omega
  have d : (0:ℤ) ≤ D-1 := by unfold D;omega
  have r : (0:ℤ) ≤ 2*l+1-(n:ℤ) := by omega
  have z : ((s:ℤ)+1)^2 ≤ n := by exact_mod_cast b
  have m : (n:ℤ)*l < e := by exact_mod_cast v
  have a : (e:ℤ)+k*n+t*n ≤ n*n+k*s+(k:ℤ)*t := by exact_mod_cast cut_B h
  have x := sq_nonneg (E-((s:ℤ)+1))
  have y := mul_nonneg i d
  have w := mul_nonneg u r
  unfold E D at *
  linarith only [z,m,a,x,y,w]

theorem cut_window_necessary (v : n*l < e) (g : n ≤ 2*l+1)
    (b : (s+1)^2 ≤ n) (h : CutGrid n e l s k t) :
    8*(e-n*l) ≤ (s+2*n-4*l)^2 := by
  have f := cut_pressure v g b h
  have u := h.many
  have p : 2*(k-l)+t ≤ s+2*n-4*l := by omega
  have m : e-n*l ≤ t*(k-l) := by
    have z := cut_A h
    rw [Nat.mul_sub]
    omega
  have d (x : ℕ) : 8*(t*x) ≤ (2*x+t)^2 := by
    have j : (8:ℤ)*(t*(x:ℤ)) ≤ (2*(x:ℤ)+t)^2 := by
      linarith only [sq_nonneg (2*(x:ℤ)-t)]
    exact_mod_cast j
  exact (Nat.mul_le_mul_left 8 m).trans ((d _).trans (Nat.pow_le_pow_left p 2))

theorem cut_window_split (p : 1 ≤ e) (v : 8*e ≤ s^2) :
    ∃ j t : ℕ, 1 ≤ j ∧ 1 ≤ t ∧ 2*j+t=s ∧ e≤t*j := by
  have n : 3 ≤ s := by
    by_contra! h
    have d := Nat.pow_le_pow_left (show s ≤ 2 by omega) 2
    norm_num at d
    omega
  let j := (s+2)/4
  let t := s-2*j
  have u : 2*j+t=s := by unfold t j;omega
  refine ⟨j,t,by unfold j;omega,by unfold t j;omega,u,?_⟩
  have i : (0:ℤ) ≤ (s:ℤ)+2-4*j := by unfold j;omega
  have w : (0:ℤ) ≤ 4*j+2-(s:ℤ) := by unfold j;omega
  have a : (s:ℤ)^2 ≤ 8*(t*(j:ℤ))+4 := by
    have g : (s:ℤ)=2*j+(t:ℤ) := by exact_mod_cast u.symm
    rw [g] at i w ⊢
    linarith only [mul_nonneg i w]
  have q : s^2 ≤ 8*(t*j)+4 := by exact_mod_cast a
  omega

end FormalResearch.Discrete.Paths.Fan
