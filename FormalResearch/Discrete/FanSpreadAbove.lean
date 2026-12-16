import FormalResearch.Discrete.FanSpreadNear

/-!
# Independent rectangles above one half intersect at bounded cost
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

theorem spread_above (r : ClusterRows A U W J i j)
    (q : 1/2 < Q) (g : Q ≤ P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (m : 1 ≤ M) (a : 2 ≤ U.card)
    (l : spreadReserve M/U.card ≤ (Q-1/2)/2) :
    Spread A p R (exp (2*spreadReserve M+1+1/(Q-1/2)+8*M)) := by
  have hp : 0 < P := by linarith only [g,q]
  have h : 1/2 ≤ P := q.le.trans g
  have b : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  have t := spread_reserve m
  obtain ⟨X,Y,xx,yy,v⟩ := spread_target hp pl e size a h m
  obtain ⟨z,_,zz,k,w,_,_⟩ := spread_hub hp e size b
  let Z := fun s => R (sides s z)
  let S := fun s => X s ∧ Z s
  have δ := sub_pos.mpr q
  have f : 1/W.card ≤ spreadReserve M/U.card :=
    div_le_div₀ (zero_le_one.trans t) t (by positivity) (by exact_mod_cast r.size)
  have d : Q-1/2 ≤ (p 1).mass S := by
    have j : P-1/W.card ≤ (p 1).mass Z := zz
    exact le_trans (by linarith only [j,xx,f,g,l]) (spread_overlap _ X Z)
  have cost : P ≤ (1+1/(Q-1/2))*(p 1).mass S := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact pl.le.trans ((one_le_div δ).mpr d |>.trans (le_add_of_nonneg_left (Law.mass_nonneg _ _)))
  have u : P ≤ (1+2*spreadReserve M/U.card)*(p 1).mass X := by
    have n : 0 ≤ spreadReserve M/U.card := by positivity
    have j : 1/2 ≤ (p 1).mass X := by linarith only [l,g,q,xx]
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left j n,xx]
  have pay : P^W.card ≤ (1+8*(M:ℝ))*(p 0).mass (fun v => v = z) := by
    rw [Law.mass_single]; exact w
  refine spread_box r hp e (by positivity) (by positivity) (by positivity) le_rfl
    (by positivity) u (Z:=Z) k cost (Y:=Y) (by simpa using yy) pay
    (fun _ u => u) (fun x y _ _ => v x y)
    (fun _ t _ _ h j => j.symm ▸ h) ?_
  rw [mul_div_cancel₀ _ (by positivity : (U.card:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (W.card:ℝ) ≠ 0)]
  linarith

end FormalResearch.Discrete.Paths.Fan
