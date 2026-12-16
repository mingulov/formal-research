import FormalResearch.Discrete.FanFiniteFour

/-!
# A three-letter fallback valid at any fixed density at most one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ}

theorem phase_weaken (v : FiniteAt A n P C) (l : m ≤ n) (c : C ≤ D) :
    FiniteAt A m P D := by
  intro V _ w p R e
  exact enlarge (v (w.trans l) p R e) c

variable {H : ℝ}

theorem phase_plain_test (h : FiniteAt A 3 P C) (i j : I) (hp : 0 < P)
    (l : L ≤ 1) (u : H ≤ 1) (o : 1 ≤ L+H) (n : 0 ≤ β) (b : β ≤ 1)
    (e : (1-β)*L+β*H = P) :
    1 ≤ C * (β / P^(parents A i).card + (L/P)^(parents A j).card +
      ((L+H-1)/P)^(parents A i ∩ parents A j).card) := by
  let p := sides (overlapEarlier L H l u o) (overlapLater β n b)
  have v : Paths.density p overlapRel = P := by
    rw [← (brush_means p overlapRel).2,← e]
    norm_num [p,brushCol,brushMark,Law.av,overlapRel,overlapLater,overlapEarlier,sides,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide]
    ring
  have m := overlap_cover hp v (h (by simp) _ _ v) i j
  have a : (p 1).mass (fun v => v ≠ 2) = L := by
    norm_num [p,Law.mass,Law.av,overlapEarlier,sides,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  rw [a,Law.mass_single] at m
  exact m


theorem phase_plain (hp : 0 < P) (pl : P ≤ 1/2) (c : 1 ≤ C)
    (n : 0 < δ) (l : δ ≤ 1/16) (z : C*δ ≤ 1/8)
    (v : FiniteAt A 3 P C) (m : 1 ≤ (parents A i ∩ parents A j).card) :
    ((parents A j).card:ℝ)*P^(parents A i).card ≤ 4*C/(δ*P/2*δ) := by
  let H := 1-P+δ*P
  let β := δ*P/2 * P^(parents A i).card
  have hh : H ≤ 1 := by unfold H; nlinarith only [hp,l]
  have h : P*(1+δ) ≤ H := by unfold H; linarith only [pl]
  have o : P+H-1 = δ*P := by unfold H; ring
  have s : β ≤ δ*P/2 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hp.le (by linarith))
  have t : δ*P/2 ≤ δ := by nlinarith only [n,pl]
  have k : β ≤ 1/2 := by linarith only [s,t,l]
  have a : 0 < β := by unfold β; positivity
  obtain ⟨L,ll,lv,lo,lm,lg,lp⟩ := finite_adjust hp (by linarith) hh o n h hh
    a.le k (by linarith only [s])
  have u := phase_plain_test v i j hp lv hh lo a.le (by linarith) lm
  have b : β / P^(parents A i).card = δ*P/2 := mul_div_cancel_right₀ _ (pow_pos hp _).ne'
  have y := pow_le_pow_of_le_one (div_nonneg (sub_nonneg.mpr lo) hp.le)
    (lg.trans (by linarith)) m
  rw [pow_one] at y
  rw [b] at u
  rw [le_div_iff₀ (by positivity)]
  by_contra! bad
  have d : 4*C ≤ ((parents A j).card:ℝ)*(β*δ) := by unfold β; linarith only [bad]
  have f := finite_low_price hp ll lp a.le n d
  have nc := zero_le_one.trans c
  linarith only [u,f,z,mul_le_mul_of_nonneg_left (y.trans lg) nc,
    mul_le_mul_of_nonneg_left t nc]

end FormalResearch.Discrete.Paths.Fan
