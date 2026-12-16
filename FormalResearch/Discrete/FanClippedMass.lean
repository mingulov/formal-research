import FormalResearch.Discrete.FanPaymentThreshold

/-!
# The row-only mixed budget

Use the entire clipped row moment, instead of its tangent
lower bound. It is positive whenever p is positive.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


def clippedMean (w : Law V) (b : V → ℝ) (P : ℝ) (d : ℕ) :=
  w.av (fun i => min 1 ((b i/P)^d))

def clippedValue (w : Law V) (b : V → ℝ) (P : ℝ) (d : ℕ) :=
  min 1 (clippedMean w b P d / P)

theorem clipped_split (hp : 0 < P) (bn : ∀ i, 0 ≤ b₀ i) (w : Law V) (d : ℕ) :
    clippedMean w b₀ P d =
      highMass w b₀ P + lowMoment (lowWeight w b₀ P) b₀ d P := by
  unfold clippedMean Law.av highMass lowMoment
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  unfold highWeight lowWeight
  rcases le_or_gt P (b₀ i) with k|k
  · rw [if_pos k,if_neg (not_lt.mpr k),min_eq_left (one_le_pow₀ ((one_le_div hp).mpr k))]
    ring
  · rw [if_neg (not_le.mpr k),if_pos k,min_eq_right
      (pow_le_one₀ (div_nonneg (bn i) hp.le) ((div_le_one hp).mpr k.le))]
    ring

theorem clipped_pos (hp : 0 < P) (bn : ∀ i, 0 ≤ b₀ i) (e : w.av b₀ = P) (d : ℕ) :
    0 < clippedValue w b₀ P d := by
  obtain ⟨i,_,v⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w.p i * b₀ i ≠ 0 from e.trans_ne hp.ne')
  have u := (mul_nonneg (w.nn i) (bn i)).lt_of_ne v.symm
  have t := pos_of_mul_pos_left u (bn i)
  have f := pos_of_mul_pos_right u (w.nn i)
  apply lt_min one_pos
  apply div_pos _ hp
  exact (mul_pos t (lt_min one_pos (pow_pos (div_pos f hp) d))).trans_le
    (single_le_sum (f:=fun i => w.p i * min 1 ((b₀ i/P)^d))
      (fun j _ => mul_nonneg (w.nn j) (le_min zero_le_one
        (pow_nonneg (div_nonneg (bn j) hp.le) _))) (mem_univ i))

theorem clipped_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1) (f : FullMixed J.card P)
    (e : w.av (degrees β G) = P) :
    Prepaid β G J P (clippedValue w (degrees β G) P J.card) w.p := by
  let b₀ := degrees β G
  let a := highMass w b₀ P
  let h := highWeight w b₀ P
  let l := lowWeight w b₀ P
  have hs (i) : h i = 0 ∨ (0 < h i ∧ P ≤ b₀ i) := (weight_split w b₀ P i).1
  have ls (i) : l i = 0 ∨ (0 < l i ∧ b₀ i < P) := (weight_split w b₀ P i).2.1
  have bn (i) : 0 ≤ b₀ i := Law.mass_nonneg _ _
  have g : clippedMean w b₀ P J.card = a + lowMoment l b₀ J.card P := clipped_split hp bn _ _
  rcases le_or_gt P a with k|ap
  · have u : 0 ≤ lowMoment l b₀ J.card P := sum_nonneg fun i _ =>
      mul_nonneg ((ls i).elim Eq.ge (fun z => z.1.le)) (pow_nonneg (div_nonneg (bn i) hp.le) _)
    have v := (one_le_div hp).mpr (k.trans ((le_add_of_nonneg_right u).trans_eq g.symm))
    rw [clippedValue,min_eq_left v]
    exact all_high hp k J
  have n := sub_pos.mpr (ap.trans pl)
  obtain ⟨la,t⟩ := weight_means (b₀:=b₀) hp e
  obtain ⟨zn,za,_,zx⟩ := rate_totals hp pl J.card (fun _ => Law.mass_one _ _) hs
  let Q := 1-excessSum h b₀ P/(1-a)
  have avg : ∑ i, l i * (b₀ i/P) = (1-a)*Q := by
    unfold Q
    rw [mul_sub,mul_one,mul_div_cancel₀ _ n.ne']
    exact t
  obtain ⟨qn,ql,ym,yl⟩ := low_moments hd hp n bn ls la avg
  obtain ⟨r,rn,rl,rj,rp,rs⟩ := full_payout hd hp pl f ap zn za qn ql rfl zx ym
  obtain ⟨θ,k,j⟩ := low_shares hd hp bn ls la yl
  apply premium_prepaid_with hd hp pl
  refine ⟨r,θ,k,j,rn,rl,rj,rp,?_⟩
  rw [clippedValue,mul_min_of_nonneg _ _ hp.le,mul_one,mul_div_cancel₀ _ hp.ne',g]
  exact rs
end FormalResearch.Discrete.Paths.Fan
