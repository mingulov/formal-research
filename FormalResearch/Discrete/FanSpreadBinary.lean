import FormalResearch.Discrete.FanSpreadCommon

/-!
# A binary product sampler with no multiplicity cost beyond width one
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem spread_binary (r : ClusterRows A U W J i j)
    (hp : 0 < P) (c : 1 ≤ K)
    (v : dichotomyScore U.card W.card P ≤ K)
    (d : U.card = 1 → (J.card:ℝ)*(1-P) ≤ K) :
    SpreadAt A 2 P (exp (48*K)) := by
  intro V _ size p R e
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  rcases pl.eq_or_lt with t|t
  · exact spread_unity r (e.trans t) (by positivity)
  by_cases high : U.card = 1 ∧ 7/8 ≤ P
  · exact spread_enlarge (spread_dense r high.1 high.2 t e size (d high.1))
      (exp_le_exp.mpr (by norm_num; linarith only [c]))
  have a : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  have easy (y : V) (g : P ≤ brushCol R (p 1) y) (f : P^U.card ≤ (p 0).p y) :
      Spread A p R (exp (48*K)) := by
    exact spread_column r hp e le_rfl le_rfl (v:=y) (by simpa using g)
      (by simpa using f) (by simp; positivity)
  rcases spread_labels size ((brush_means p R).2.trans e) with
    ⟨y,g,h⟩ | ⟨x,y,pair,n,l,g,m⟩
  · exact easy y g ((pow_le_one₀ hp.le pl).trans_eq h.symm)
  rcases le_total (P^U.card) ((p 0).p y) with u|u
  · exact easy y g u
  by_cases b : U.card = 1 → (p 0).p y ≤ P/2
  swap
  · push Not at b
    have z := lt_of_not_ge (show ¬7/8 ≤ P from fun h => high ⟨b.1,h⟩)
    have k : (J.card:ℝ) ≤ 8*K := by
      linarith only [d b.1,mul_le_mul_of_nonneg_left z.le (Nat.cast_nonneg J.card)]
    exact spread_column r hp e le_rfl zero_le_one (v:=y) (by simpa using g)
      (by rw [b.1,pow_one]; linarith only [b.2]) (by linarith only [c,k])
  have h := (brush_col (R:=R) (p 1) y).2
  rcases le_or_gt (brushCol R (p 1) x+brushCol R (p 1) y) 1 with o|o
  swap
  · have z := spread_nested size (l.trans_lt t) o
    have j := spread_low_mass hp t a ((p 0).nn y) u b m l h
    exact spread_enlarge (spread_common r hp t e pair g m u j z)
      (exp_le_exp.mpr (by linarith only [c]))
  obtain ⟨p',q,w⟩ := spread_disjoint_low hp t a ((p 0).nn y) u b m l h g o
  have k : P^U.card ≤ (p 0).p x := by
    have j := pow_le_pow_of_le_one hp.le pl a
    rw [pow_one] at j
    linarith only [p',q,n,j]
  have nn : 0 ≤ (1-2*P)*P^(U.card-1) :=
    mul_nonneg (by linarith only [p']) (pow_nonneg hp.le _)
  refine spread_column r hp e (mul_nonneg (by norm_num) nn) le_rfl w (by simpa using k) ?_
  have z : (U.card:ℝ)+W.card+1 ≤ 3*W.card := by
    exact_mod_cast (show U.card+W.card+1 ≤ 3*W.card by have := r.size; omega)
  unfold dichotomyScore at v
  linarith only [mul_le_mul_of_nonneg_right z nn,v,c]

end FormalResearch.Discrete.Paths.Fan
