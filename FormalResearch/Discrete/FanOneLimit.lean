import FormalResearch.Discrete.FanCriticalLimit

/-!
# Exact value of the one-center critical profile

The scalar lower line is sharp for one center. The attaining
nonnegative jump law places its entire positive mass at L+t.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem critical_root (h : 0 < L) :
    ∃ t : ℝ, 0 < t ∧ exp t = 1+L+t := by
  let a := L+1
  let g (x : ℝ) := exp x - 1 - x
  have n : 0 ≤ a := by unfold a; positivity
  have c : Continuous g := by unfold g; fun_prop
  have u : g 0 < L := by simpa [g] using h
  have b : L < g (a+a) := by
    unfold g
    rw [exp_add]
    have z := mul_self_le_mul_self (show 0 ≤ a+1 by positivity) (add_one_le_exp a)
    unfold a at *
    nlinarith only [z,h,sq_nonneg L]
  obtain ⟨t,t₀,e⟩ := intermediate_value_Ioo (add_nonneg n n) c.continuousOn ⟨u,b⟩
  exact ⟨t,t₀.1,by unfold g at e; linarith only [e]⟩

theorem critical_line (hs : 1 ≤ s) (h : 0 ≤ L) (e : exp x = 1+L+x) :
    1-exp (-x)*L ≤ iidValue s L := by
  apply le_csInf (show (iidValues s L).Nonempty from ⟨_,iid_const hs h⟩)
  rintro z ⟨V,inst,w,f,n,m,rfl⟩
  have g (a : ℝ) (ha : 0 ≤ a) : 1-exp (-x)*a ≤ payoff L a := by
    refine le_min (sub_le_self _ (by positivity)) ?_
    rw [exp_neg,inv_mul_eq_div,sub_le_comm,le_div_iff₀ (exp_pos x),
      sub_mul,one_mul,← exp_add,e]
    linarith only [add_one_le_exp (L-a+x)]
  have t := (iid (Fin s) w).av_le (fun z => g (∑ i, f (z i)) (sum_nonneg fun _ _ => n _))
  rw [Law.av_sub,Law.av_const,Law.av_scale,iid_av_total,card_univ,Fintype.card_fin,m] at t
  exact t

theorem iid_one (h : 0 < L) (n : 0 < x) (e : exp x = 1+L+x) :
    iidValue 1 L = (1+x)/exp x := by
  have u : 1-exp (-x)*L = (1+x)/exp x := by
    rw [exp_neg,e]
    field_simp
    ring
  refine le_antisymm ?_ (u.symm.le.trans (critical_line le_rfl h.le e))
  let p := L/(L+x)
  have pl : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let w := coin p (by unfold p; positivity) pl
  let f (z : Bool) := if z then L+x else 0
  have m : (1:ℕ)*w.av f = L := by
    simpa [Law.av,w,coin,f,p] using div_mul_cancel₀ L (show L+x ≠ 0 by positivity)
  have nn (a) : 0 ≤ f a := by unfold f; split <;> positivity
  refine (iid_test nn m).trans_eq ?_
  unfold trialValue
  simp only [Fin.sum_univ_one]
  rw [iid_av w 0 (fun y => payoff L (f y))]
  have z : payoff L (L+x) = exp (-x) := by
    rw [payoff,show L-(L+x) = -x by ring,min_eq_right (exp_le_one_iff.mpr (by linarith))]
  have b : payoff L 0 = 1 := by rw [payoff,sub_zero,min_eq_left (one_le_exp_iff.mpr h.le)]
  simp only [Law.av,Fintype.sum_bool,w,coin,f,↓reduceIte,Bool.false_eq_true,z,b,p]
  rw [exp_neg,e]
  field_simp
  ring

theorem star_critical_limit (P : ℕ → ℝ)
    (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (h : 0 < L) (lim : Tendsto (fun d : ℕ => (d:ℝ)*(1-P d)) atTop (𝓝 L))
    (n : 0 < x) (e : exp x = 1+L+x) :
    Tendsto (fun d => priceAt 1 d (P d)) atTop (𝓝 (exp x/(1+x))) := by
  have g := critical_limit (s:=1) le_rfl P hp h.le (by simpa using lim)
  rwa [iid_one h n e,inv_div] at g

end FormalResearch.Discrete.Paths.Fan
