import FormalResearch.Discrete.FanVariational

/-!
# Uniform regularity of the scalar profile

Every width gives a nonincreasing one-Lipschitz function. Its
lower bound is uniform on every bounded critical window.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem payoff_line (h : 0 ≤ L) (n : 0 ≤ x) :
    1+L-x ≤ (1+L)*payoff L x := by
  rcases le_total x L with e|e
  · rw [payoff,min_eq_left (one_le_exp_iff.mpr (by linarith)),mul_one]
    linarith
  rw [payoff,min_eq_right (exp_le_one_iff.mpr (by linarith))]
  linarith only [add_one_le_exp (L-x),mul_nonneg h (exp_pos (L-x)).le]

theorem iid_positive (hs : 1 ≤ s) (h : 0 ≤ L) : 1/(1+L) ≤ iidValue s L := by
  apply le_csInf (show (iidValues s L).Nonempty from ⟨_,iid_const hs h⟩)
  rintro z ⟨V,inst,w,f,n,e,rfl⟩
  have t := (iid (Fin s) w).av_le (fun x => payoff_line h
    (sum_nonneg (s:=(univ : Finset (Fin s))) (fun i _ => n (x i))))
  rw [Law.av_sub,Law.av_const,iid_av_total,card_univ,Fintype.card_fin,e,Law.av_scale] at t
  rw [div_le_iff₀ (by positivity),mul_comm]
  unfold trialValue
  linarith only [t]

theorem payoff_scale (h : 0 ≤ L) (n : 0 ≤ x) (t : 0 ≤ a) (u : a ≤ 1) :
    payoff L x ≤ payoff (a*L) (a*x) ∧
      payoff (a*L) (a*x) ≤ payoff L x + (1-a)*x := by
  have f := mul_nonneg (sub_nonneg.mpr u) n
  rcases le_total x L with e|e
  · have m := mul_le_mul_of_nonneg_left e t
    rw [payoff,payoff,min_eq_left (one_le_exp_iff.mpr (by linarith : 0 ≤ L-x)),
      min_eq_left (one_le_exp_iff.mpr (by linarith))]
    exact ⟨le_rfl,le_add_of_nonneg_right f⟩
  let y := a*L-a*x
  have m : y ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left e t)
  have z : L-x ≤ y := by unfold y; linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr e)]
  rw [payoff,payoff,min_eq_right (exp_le_one_iff.mpr (by linarith : L-x ≤ 0)),
    min_eq_right (exp_le_one_iff.mpr m)]
  refine ⟨exp_le_exp.mpr z,?_⟩
  have g := mul_le_mul_of_nonneg_right (add_one_le_exp (L-x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at g
  have b := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr m) (sub_nonneg.mpr z)
  change exp y ≤ _
  have j : y-(L-x) ≤ (1-a)*x := by unfold y; linarith only [mul_nonneg (sub_nonneg.mpr u) h]
  linarith only [b,j,g]

theorem trial_scale (n : ∀ i, 0 ≤ f i) (e : s*w.av f = L) (h : 0 ≤ L)
    (t : 0 ≤ a) (u : a ≤ 1) :
    let z := trialValue s (a*L) w (fun i => a*f i)
    z ∈ iidValues s (a*L) ∧ trialValue s L w f ≤ z ∧ z ≤ trialValue s L w f + (1-a)*L := by
  let g (i : V) := a*f i
  have m : s*w.av g = a*L := by
    unfold g
    rw [Law.av_scale,mul_left_comm,e]
  refine ⟨⟨V,_,w,g,fun i => mul_nonneg t (n i),m,rfl⟩,?_⟩
  let v := iid (Fin s) w
  have z (x : Fin s → V) : payoff L (∑ i, f (x i)) ≤ payoff (a*L) (∑ i, g (x i)) ∧
      payoff (a*L) (∑ i, g (x i)) ≤ payoff L (∑ i, f (x i)) + (1-a)*(∑ i, f (x i)) := by
    unfold g
    rw [← mul_sum]
    exact payoff_scale h (sum_nonneg fun _ _ => n _) t u
  have b := v.av_le (fun x => (z x).2)
  rw [Law.av_add,Law.av_scale] at b
  unfold v at b
  rw [iid_av_total,card_univ,Fintype.card_fin,e] at b
  exact ⟨v.av_le (fun x => (z x).1),b⟩

end FormalResearch.Discrete.Paths.Fan
