import FormalResearch.Discrete.FanLowAverage

/-!
# Combining the scalar and averaged constraints

Choose a common low-row rate. The high allocation is shared in
proportion to low-row premiums, including zeros of the low degrees.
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


theorem low_shares (_hd : 2 ≤ d) (hp : 0 < P) (bl : ∀ i, 0 ≤ b₀ i)
    (g : ∀ i, l i = 0 ∨ (0 < l i ∧ b₀ i < P))
    (e : ∑ i, l i = L) (n : lowMoment l b₀ d P < L) :
    ∃ θ : Law V, (∀ i, 0 < θ.p i → b₀ i < P) ∧
      ∀ i, l i * (1-(b₀ i/P)^d) = θ.p i * (L-lowMoment l b₀ d P) := by
  let f (i : V) := l i * (1-(b₀ i/P)^d)
  have v := sub_pos.mpr n
  have t (i : V) : 0 ≤ f i := by
    rcases g i with z|⟨u,w⟩
    · simp [f,z]
    · exact mul_nonneg u.le (sub_nonneg.mpr (pow_le_one₀ (div_nonneg (bl i) hp.le)
        ((div_le_one hp).mpr w.le)))
  have k : ∑ i, f i = L-lowMoment l b₀ d P := by
    simp only [f,lowMoment,mul_sub,mul_one,sum_sub_distrib,e]
  let θ : Law V := ⟨fun i => f i/(L-lowMoment l b₀ d P),fun i => div_nonneg (t i) v.le,
    by rw [← sum_div,k,div_self v.ne']⟩
  refine ⟨θ,?_,fun i => (div_mul_cancel₀ _ v.ne').symm⟩
  intro i hi
  rcases g i with z|⟨_,u⟩
  · simp [θ,f,z] at hi
  · exact u

theorem premium_plan (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (bn : ∀ i, 0 ≤ b₀ i) (bl : ∀ i, b₀ i ≤ 1) (e : w.av b₀ = P)
    (ap : highMass w b₀ P < P) :
    let a := highMass w b₀ P
    let h := highWeight w b₀ P
    let l := lowWeight w b₀ P
    ∃ r : ℝ, ∃ θ : Law V,
      (∀ i, 0 < θ.p i → b₀ i < P) ∧
      (∀ i, l i*(1-(b₀ i/P)^d) = θ.p i * ((1-a)-lowMoment l b₀ d P)) ∧
      0 ≤ r ∧ r ≤ 1 ∧ r*(1-a) ≤ P-a+rateSum h b₀ d P ∧
      a+r*lowMoment l b₀ d P ≤ P ∧
      P*orValue d P (remainingPoint P a) ≤ a+r*lowMoment l b₀ d P := by
  intro a h l
  have hs (i) : h i = 0 ∨ (0 < h i ∧ P ≤ b₀ i) := (weight_split w b₀ P i).1
  have ls (i) : l i = 0 ∨ (0 < l i ∧ b₀ i < P) := (weight_split w b₀ P i).2.1
  have an : 0 ≤ a := sum_nonneg (fun i _ => (hs i).elim Eq.ge fun z => z.1.le)
  have f := sub_pos.mpr (ap.trans pl)
  obtain ⟨la,t⟩ := weight_means hp e
  obtain ⟨zn,za,xu,zx⟩ := rate_totals hp pl d bl hs
  obtain ⟨q,_,q₀⟩ := remaining_spec hp pl an ap
  let Q := 1-excessSum h b₀ P/(1-a)
  have avg : ∑ i, l i * (b₀ i/P) = (1-a)*Q := by
    unfold Q
    rw [mul_sub,mul_one,mul_div_cancel₀ _ f.ne']
    exact t
  obtain ⟨_,ql,ym,yl⟩ := low_moments hd hp f bn ls la avg
  have u : remainingPoint P a ≤ Q := by
    rw [q₀]
    exact sub_le_sub_left (div_le_div_of_nonneg_right xu f.le) _
  have g := premium_bound hd f ap zn za q.1 q.2 u ql rfl q₀ zx
  rw [← remaining_cap hd hp pl an ap] at g
  obtain ⟨r,rn,rl,rj,rp,rs⟩ := payout_select f
    (le_min f.le (add_nonneg (sub_nonneg.mpr ap.le) zn))
    (min_le_left _ _) ap ym (mul_le_of_le_one_right hp.le (orValue_le _ _ _)) g
  obtain ⟨θ,k,j⟩ := low_shares hd hp bn ls la yl
  exact ⟨r,θ,k,j,rn,rl,rj.trans (min_le_right _ _),rp,rs⟩
end FormalResearch.Discrete.Paths.Fan
