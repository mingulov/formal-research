import FormalResearch.Discrete.FanApertureBand

/-!
# From a compact window to all high densities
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

theorem aperture_peak_short (s : ClusterRows A U W J i j) (len : J.card = d)
    (q : 1/2 < Q) (l : Q ≤ P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (a : (U.card:ℝ) ≤ K)
    (b : 1/(W.card:ℝ) ≤ (Q-1/2)/2) :
    Spread A p R (exp ((K+1)*(M/(Q-1/2))+1+(d:ℝ)*(2/(Q-1/2))+8*M)) := by
  have hp : 0 < P := by linarith
  have n := sub_pos.mpr q
  have nb : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared s).2⟩
  obtain ⟨y,_,u,v,k,_,_⟩ := spread_hub hp e size nb
  let X := fun x => (Q-1/2)/2 ≤ brushRow R (p 0) x
  let Z := fun x => R (sides x y)
  have hx : P-(Q-1/2)/2 ≤ (p 1).mass X := by
    have w := spread_average ((brush_means p R).1.trans e) (fun x => (brush_row _ x).2)
      ((Q-1/2)/2)
    exact w.trans (mul_le_of_le_one_left (Law.mass_nonneg _ _) (sub_le_self _ (by positivity)))
  have g : Q-1/2 ≤ (p 1).mass (fun x => X x ∧ Z x) := by
    change _ ≤ (p 1).mass Z at u
    exact le_trans (by linarith only [hx,u,l,b]) (spread_overlap _ X Z)
  obtain ⟨x,⟨m,t⟩,f⟩ := spread_max size (n.trans_le g)
  let S := fun a => a = x
  let Y := fun t => R (sides x t)
  have w : P ≤ (1+(M:ℝ)/(Q-1/2))*(p 1).mass S := by
    unfold S
    rw [Law.mass_single,add_mul,one_mul,div_mul_eq_mul_div]
    exact pl.le.trans ((one_le_div n).mpr (g.trans f) |>.trans (le_add_of_nonneg_left (Law.nn _ _)))
  have r : P^U.card ≤ (1+2/(Q-1/2))*(p 0).mass Y := by
    have h : (Q-1/2)/2 ≤ (p 0).mass Y := m
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    refine (pow_le_one₀ hp.le pl.le).trans (le_trans ?_ (le_add_of_nonneg_left (Law.mass_nonneg _ _)))
    exact (one_le_div n).mpr (by linarith only [h])
  have z : P^W.card ≤ (1+8*(M:ℝ))*(p 0).mass (fun v => v = y) := by
    rw [Law.mass_single]; exact k
  refine spread_box s hp e (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) w (Z:=Z) v w r z (fun u q => ⟨q,by change u=x at q; exact q.symm ▸ t⟩)
    (fun u _ _ _ h j => by change u=x at h; exact h.symm ▸ j)
    (fun _ u _ _ h j => by change u=y at j; exact j.symm ▸ h) ?_
  rw [len,mul_one_div_cancel (by positivity : (W.card:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ (M:ℝ)/(Q-1/2) by positivity)]

end FormalResearch.Discrete.Paths.Fan
