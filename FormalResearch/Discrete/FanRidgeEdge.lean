import FormalResearch.Discrete.FanRidgeCount

/-!
# A two-threshold sampling theorem at half density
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
variable {u t τ σ ρ ε s x : ℝ}

/-- The necessary disjunction uses thresholds P and Q, not a
single effective copy price. -/
theorem ridge_edge (e : Paths.density p R = 1/2) (size : Fintype.card V ≤ M)
    (n : 0 < ε) (l : ε ≤ P) (g : P+ε ≤ Q) (j : Q ≤ u) (m : u ≤ 1/4)
    (b : 2*P+((M:ℝ)-2)*Q+ε ≤ 1) (d : ((M:ℝ)-1)*Q ≤ 1)
    (o : 0 < τ) (t : τ ≤ 1/32) (a : 0 < α) (k : 128*(M*α)=ε*u) :
    ridgeEdge R (p 1) (p 0) u P Q τ α := by
  by_contra z
  obtain ⟨f,h⟩ := brush_means p R
  exact ridge_count ⟨size,n,l,g,j,m,b,o,t,a,k,h.trans e,f.trans e,z⟩ d

end FormalResearch.Discrete.Paths.Fan
