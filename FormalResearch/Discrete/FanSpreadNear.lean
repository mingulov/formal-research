import FormalResearch.Discrete.FanSpreadFar

/-!
# A common neighborhood when the density approaches one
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

theorem spread_near_charge (hp : 0 < P) (pl : P < 1) (ha : 1 ≤ a)
    (n : 0 ≤ h) (v : (1-P^a)*h ≤ M*(1-P))
    (l : (a:ℝ)*(1-P) ≤ 162*M) :
    h ≤ spreadReserve M/a := by
  have t := overlap_decay (sub_nonneg.mpr pl.le) (by linarith only [hp]) a
  rw [sub_sub_cancel] at t
  have f : (a:ℝ)*(1-P) ≤ (1+a*(1-P))*(1-P^a) := by linarith only [t]
  have g := mul_le_mul_of_nonneg_left v
    (show 0 ≤ 1+(a:ℝ)*(1-P) by have := sub_nonneg.mpr pl.le; positivity)
  have s : 0 < 1-P := sub_pos.mpr pl
  rw [le_div_iff₀ (by positivity),spreadReserve]
  apply le_of_mul_le_mul_right _ s
  linarith only [g,mul_le_mul_of_nonneg_right f n,
    mul_le_mul_of_nonneg_right l (mul_nonneg (Nat.cast_nonneg M) s.le)]

theorem spread_target_near (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (ha : 1 ≤ a)
    (l : (a:ℝ)*(1-P) ≤ 162*M) :
    spreadTarget p R M a P := by
  let X := fun s => (M:ℝ)*(1-brushRow R (p 0) s) < 1-P^a
  let Y := fun t => 1-P^a ≤ (M:ℝ)*(p 0).p t
  refine ⟨X,Y,?_,?_,?_⟩
  · have v : (1-P^a)*(p 1).mass (fun s => ¬X s) ≤ M*(1-P) := by
      rw [← e,← (brush_means p R).1,Law.mass,← Law.av_scale]
      conv_rhs => rhs; lhs; rw [← (p 1).av_const 1]
      rw [← Law.av_sub,← Law.av_scale]
      apply Law.av_le
      intro x
      rw [(brush_means p R).1,e]
      split
      · rename_i w
        rw [mul_one]
        exact le_of_not_gt w
      rw [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (brush_row _ _).2)
    have w := spread_near_charge hp pl ha ((p 1).mass_nonneg _) v l
    rw [mass_compl] at w
    linarith only [pl,w]
  · have h : (p 0).mass (fun s => ¬Y s) ≤ 1-P^a := by
      by_contra! g
      have k := sub_nonneg.mpr (pow_le_one₀ (n:=a) hp.le pl.le)
      obtain ⟨s,u,b⟩ := spread_max size (k.trans_lt g)
      exact u (g.le.trans b)
    rw [mass_compl] at h
    linarith only [h]
  intro s t u v
  by_contra bad
  have k : (p 0).p t ≤ 1-brushRow R (p 0) s := by
    rw [← Law.mass_single]
    change _ ≤ 1-(p 0).mass (fun y => R (sides s y))
    rw [← mass_compl]
    exact Law.mass_le _ fun _ h => h.symm ▸ bad
  exact u.not_ge (v.trans (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg M)))

theorem spread_target (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (ha : 2 ≤ a) (h : 1/2 ≤ P) (m : 1 ≤ M) :
    spreadTarget p R M a P := by
  rcases le_total (162*(M:ℝ)) (a*(1-P)) with l|l
  · exact spread_target_far hp e size ha h m l
  exact spread_target_near hp pl e size (by omega) l

end FormalResearch.Discrete.Paths.Fan
