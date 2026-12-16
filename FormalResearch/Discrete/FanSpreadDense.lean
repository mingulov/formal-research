import FormalResearch.Discrete.FanSpreadHub

/-!
# A singleton-width product law near full density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

/-- High density makes unrestrictedly many unit-width copies harmless
when their total expected number of prior failures is bounded. -/
theorem spread_dense (r : ClusterRows A U W J i j) (a : U.card = 1)
    (high : 7/8 ≤ P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (c : (J.card:ℝ)*(1-P) ≤ K) :
    Spread A p R (exp (16*M+1+6*K)) := by
  have hp : 0 < P := by linarith only [high]
  have nb : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  obtain ⟨y,d,_,v,k,_,_⟩ := spread_hub hp e size nb
  let X := fun s => 1-4*(1-P) ≤ brushRow R (p 0) s
  let Z := fun s => R (sides s y)
  have h : 3/4 ≤ (p 1).mass X := by
    have w := spread_average ((brush_means p R).1.trans e) (fun x => (brush_row _ x).2)
      (1-4*(1-P))
    change _ ≤ _*(p 1).mass X at w
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pl)
    linarith only [w]
  have u : 1/2 ≤ (p 1).mass (fun s => X s ∧ Z s) := by
    have g : 7/8*P ≤ (p 1).mass Z := d
    exact le_trans (by linarith only [g,h,high]) (spread_overlap (p 1) X Z)
  obtain ⟨x,⟨m,t⟩,f⟩ := spread_max size ((by norm_num : (0:ℝ) < 1/2).trans_le u)
  let S := fun s => s = x
  let Y := fun t => R (sides x t)
  have s : P ≤ (1+4*(M:ℝ))*(p 1).mass S := by
    unfold S
    rw [Law.mass_single]
    linarith only [u,f,pl,(p 1).nn x]
  have g : P^U.card ≤ (1+6*(1-P))*(p 0).mass Y := by
    rw [a,pow_one]
    have l : 1-4*(1-P) ≤ (p 0).mass Y := m
    have j : 1/2 ≤ (p 0).mass Y := by linarith only [l,high]
    linarith only [l,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr pl.le)]
  have z : 0 ≤ 6*(1-P) := by linarith only [pl]
  have w : P^W.card ≤ (1+8*(M:ℝ))*(p 0).mass (fun v => v = y) := by
    rw [Law.mass_single]; exact k
  refine spread_box r hp e (by positivity) (by positivity) (by positivity) z (by positivity)
    s (Z:=Z) v s g w (fun l q => ⟨q,by change l=x at q; exact q.symm ▸ t⟩)
    (fun l _ _ _ h j => by change l=x at h; exact h.symm ▸ j)
    (fun _ l _ _ h j => by change l=y at j; exact j.symm ▸ h) ?_
  rw [a,Nat.cast_one,mul_one_div_cancel (by positivity : (W.card:ℝ) ≠ 0)]
  linarith only [c]

end FormalResearch.Discrete.Paths.Fan
