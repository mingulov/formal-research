import FormalResearch.Discrete.FanCuspBound

/-!
# A single positive witness for all joint laws
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}

/-- One full-support witness, chosen before the candidate factor
or the competing compatible law. The widths are not shifted. -/
theorem cusp_witness (r : ClusterRows A U W J i j)
    (m' : 3 ≤ m) (a : m+1=2^U.card) (q : 1 ≤ L)
    (b : 2*(m:ℝ)^2*L*U.card*log L ≤ W.card)
    (d : (2*(m:ℝ)+3)*U.card*log L ≤ J.card) :
    ∃ p : Fin 2 → Law (CuspLetter m), (∀ i v, 0 < (p i).p v) ∧
      Paths.density p (cuspRel m)=1/2 ∧
      ∀ C, Atomic A p (cuspRel m) C → L^U.card ≤ (3*m+2)*C := by
  have w : (3:ℝ) ≤ m := by exact_mod_cast m'
  obtain ⟨x,y,z,β,f,g,l,j',e,n,c,t,u,s⟩ := cusp_ingredients w q
  let p := sides (cuspLaw m x y z f g l e) (cuspLaw m (β/2) β β (by positivity) j' j' n)
  have h : Paths.density p (cuspRel m) = 1/2 := by rw [cusp_density,c]
  refine ⟨p,?_,h,?_⟩
  · intro i v
    fin_cases i
    · exact cusp_pos (o:=n) (f:=by positivity) (g:=j') (h':=j') v
    exact cusp_pos (o:=e) (f:=f) (g:=g) (h':=l) v
  intro C G
  have v : ∀ t, brushCol (cuspRel m) (p 1) (cuspCold m t) ≤ x+z := by
    intro t
    rcases t with _|i
    · change brushCol (cuspRel m) (cuspLaw m x y z f g l e) none ≤ _
      rw [cusp_residual]
      exact le_add_of_nonneg_right l.le
    exact (cusp_normal (o:=e) (f:=f) (g:=g) (h':=l) i).le
  have k := cusp_cover (β:=β) (z:=z) r h G v (fun v => by cases v <;> rfl) (fun _ => rfl)
  have p' := zero_lt_one.trans_le q
  have j : (0:ℝ) < m := by linarith only [w]
  refine cusp_pay (zero_le_one.trans (cap_ge_one G)) p' k
    (cusp_decay q (by positivity) u (by positivity) b) ?_ ?_
  · rw [show β/(1/2)^U.card=β*(m+1) by
      rw [div_eq_iff (by positivity)]
      linarith only [congrArg (fun x : ℝ => β*x) (cusp_power _ a)]]
    exact cusp_decay q (by positivity) s (by positivity) d
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) t

end FormalResearch.Discrete.Paths.Fan
