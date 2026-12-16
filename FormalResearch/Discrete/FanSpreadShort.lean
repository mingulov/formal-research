import FormalResearch.Discrete.FanSpreadJoint

/-!
# Short blocks cost nothing per repetition once the width reaches two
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

theorem spread_row (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) {u : ℝ} (t : u = P/2 ∨ u = P^2) :
    ∃ x, P ≤ (1+2*(M:ℝ))*(p 1).p x ∧ u ≤ brushRow R (p 0) x := by
  let X := fun x => u ≤ brushRow R (p 0) x
  have h : P-u ≤ (1-u)*(p 1).mass X :=
    spread_average ((brush_means p R).1.trans e) (fun x => (brush_row _ _).2) u
  have z : P/2 ≤ (p 1).mass X := by
    rcases t with t|t
    · rw [t] at h
      linarith only [h,mul_nonneg hp.le ((p 1).mass_nonneg X)]
    rw [t] at h
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pl)
    linarith only [h,mul_nonneg (sq_nonneg (1-P)) ((p 1).mass_nonneg X)]
  obtain ⟨x,v,g⟩ := spread_max size ((by positivity : 0 < P/2).trans_le z)
  exact ⟨x,by linarith only [z,g,(p 1).nn x],v⟩

theorem spread_short (r : ClusterRows A U W J i j) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (size : Fintype.card V ≤ M)
    (b : (W.card:ℝ) ≤ K) (n : 0 ≤ D) (d : U.card = 1 → (J.card:ℝ) ≤ D) :
    Spread A p R (exp ((2*K+1)*(2*M)+D+1)) := by
  have a : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  have u : (U.card:ℝ) ≤ K := (show (U.card:ℝ) ≤ W.card by exact_mod_cast r.size).trans b
  have w := mul_le_mul_of_nonneg_right (show (U.card:ℝ)+W.card+1 ≤ 2*K+1 by linarith only [u,b])
    (show (0:ℝ) ≤ 2*M by positivity)
  let y : ℝ := if U.card = 1 then 1 else 0
  have r' : ∃ x, P ≤ (1+2*(M:ℝ))*(p 1).p x ∧
      P^U.card ≤ (1+y)*brushRow R (p 0) x := by
    rcases a.eq_or_lt with h|h
    · obtain ⟨x,l,m⟩ := spread_row hp pl e size (Or.inl rfl)
      exact ⟨x,l,by rw [h.symm,pow_one,show y=1 by simp [y,h.symm]]; linarith only [m]⟩
    obtain ⟨x,l,m⟩ := spread_row hp pl e size (Or.inr rfl)
    refine ⟨x,l,?_⟩
    rw [show y=0 by simp [y,h.ne'],add_zero,one_mul]
    exact (pow_le_pow_of_le_one hp.le pl.le (by omega : 2 ≤ U.card)).trans m
  obtain ⟨x,v,g⟩ := r'
  have k : 0 ≤ y := by unfold y; split <;> norm_num
  rw [← Law.mass_single] at v
  refine spread_flat r hp e (by positivity) k v (Y:=fun t => R (sides x t)) g
    (fun _ _ _ _ t v => t.symm ▸ v) ?_
  unfold y
  split
  · rename_i h
    linarith only [w,d h]
  linarith only [w,n]

end FormalResearch.Discrete.Paths.Fan
