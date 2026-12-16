import FormalResearch.Discrete.FanCutoffPressure

/-!
# Exact obstruction windows with a small row cap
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

/-- Conversely the linear budget pays both cuts, with no size condition. -/
theorem cut_budget (p : k ≤ n) (q : t ≤ n) (u : l+1 ≤ k) (r : 1 ≤ t)
    (g : n ≤ k+l) (a : e+t*l ≤ n*l+t*k)
    (w : 2*k+2*l+t ≤ s+2*n) : CutGrid n e l s k t := by
  have i : e+k*n+t*n ≤ n*n+k*s+k*t := by
    have h : t ≤ s := by omega
    have x := Nat.mul_le_mul_right (s+t) (show n+(k-l) ≤ 2*k by omega)
    have y := Nat.mul_le_mul_left (k-l) (show t+t ≤ s+t by omega)
    have z := Nat.mul_le_mul_left n w
    have j : (k-l)*t+l*t=k*t := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
    linarith only [x,y,z,j,a]
  refine ⟨p,q,u,r,?_,?_,g⟩
  · rw [Nat.sub_mul]
    omega
  have b := Nat.mul_le_mul_right (n-t) p
  rw [Nat.sub_mul]
  have f : e+k*(n-t) ≤ k*s+n*(n-t) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm n t]
    have := Nat.mul_le_mul_left k q
    omega
  omega

theorem cut_window_sufficient (v : n*l < e) (g : n ≤ 2*l+1)
    (d : s ≤ l) (h : 8*(e-n*l) ≤ (s+2*n-4*l)^2) :
    ∃ k t, CutGrid n e l s k t := by
  obtain ⟨j,t,p,r,z,m⟩ := cut_window_split (by omega : 1 ≤ e-n*l) h
  refine ⟨l+j,t,cut_budget (by omega) (by omega) (by omega) r (by omega) ?_ (by omega)⟩
  rw [mul_add t]
  omega

theorem cut_window (v : n*l < e) (g : n ≤ 2*l+1) (d : s ≤ l)
    (b : (s+1)^2 ≤ n) :
    (∃ k t, CutGrid n e l s k t) ↔ 8*(e-n*l) ≤ (s+2*n-4*l)^2 := by
  constructor
  · rintro ⟨k,t,h⟩
    exact cut_window_necessary v g b h
  exact cut_window_sufficient v g d

end FormalResearch.Discrete.Paths.Fan
