import FormalResearch.Discrete.FanRidgeCover

/-!
# Two independent column prices at exactly half density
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

variable {r x' z' : ℝ}

theorem ridge_density {f : 0 < x} {g : 0 < x'} {h' : 0 < z'} {o : x+x'+m*z'=1}
    {i : 0 < r} {j' : 0 < P} {k' : 0 < Q} {v' : r+P+m*Q=1} :
    Paths.density (sides (cuspLaw m x x' z' f g h' o) (cuspLaw m r P Q i j' k' v'))
        (cuspRel m) = r*x + (P*(1-x)+Q*(m*(x+z'))) := by
  rw [← (brush_means _ _).2]
  simp only [sides,if_true,show (1:Fin 2) ≠ 0 by decide,if_false,cusp_av,
    cusp_hub,cusp_residual,cusp_normal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem ridge_inputs (t : 0 < a) (b : 1 ≤ L) (p : 0 < D)
    (u : D*(2*P+m*Q-1)=a*(1-2*P)) (j : 2*(a+(m+1)*D) ≤ L) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+m*z=1 ∧
      (1-P-m*Q)*x+(P*(1-x)+Q*(m*(x+z)))=1/2 ∧ 2*z*L=D ∧
      2*(x+z)=1-1/(L/a) := by
  have ap : (0:ℝ) < a := by exact_mod_cast t
  have lp := zero_lt_one.trans_le b
  let z := D/(2*L)
  let x := 1/2-(a+D)/(2*L)
  let y := 1-x-m*z
  have d : 2*z*L=D := by unfold z;field_simp
  have e : 2*x*L=L-(a+D) := by unfold x;field_simp
  have g : 0 ≤ (m:ℝ)*D := by positivity
  refine ⟨x,y,z,?_,?_,by unfold z;positivity,by unfold y;ring,?_,d,?_⟩
  · apply pos_of_mul_pos_left (show 0 < _ * L from ?_) lp.le
    linarith only [e,j,g,lp]
  · apply pos_of_mul_pos_left (show 0 < _ * L from ?_) lp.le
    unfold y
    linarith only [e,j,lp,ap,p,congrArg (fun z => (m:ℝ)*z) d]
  · apply mul_right_cancel₀ lp.ne'
    linarith only [e,u,congrArg (fun w => P*w) e,congrArg (fun w => m*Q*w) d]
  unfold x z
  field_simp
  ring

end FormalResearch.Discrete.Paths.Fan
