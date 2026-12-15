import FormalResearch.Discrete.FanNoSmall

/-!
# Evaluation on laws supported on zero and large jumps

Whenever one positive atom suffices to cross the threshold,
only the Laplace transform and the atom at zero remain.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem full_trial (s : ℕ) (h : 0 ≤ L) (n : ∀ i, 0 ≤ f i)
    (e : ∀ i, 0 < w.p i → 0 < f i → L ≤ f i) :
    trialValue s L w f = exp L * (w.av (fun a => exp (-f a)))^s -
      (exp L - 1) * (w.mass (fun a => f a = 0))^s := by
  let v := iid (Fin s) w
  have t : trialValue s L w f = v.av (fun x =>
      exp L * (∏ i, exp (-f (x i))) -
      (exp L-1) * (if ∀ i, f (x i) = 0 then (1:ℝ) else 0)) := by
    apply Law.av_congr
    intro x g
    by_cases b : ∀ i, f (x i) = 0
    · simp [b,payoff,one_le_exp_iff.mpr h]
    obtain ⟨i,u⟩ := not_forall.mp b
    have r : 0 < w.p (x i) := lt_of_le_of_ne (w.nn _) (Ne.symm (fun z =>
      g.ne' (prod_eq_zero (s:=univ) (f:=fun i => w.p (x i)) (mem_univ i) z)))
    have m : L ≤ ∑ j, f (x j) := (e _ r (lt_of_le_of_ne (n _) (Ne.symm u))).trans
      (single_le_sum (f:=fun i => f (x i)) (fun k _ => n _) (mem_univ i))
    rw [if_neg b,mul_zero,sub_zero,payoff,min_eq_right (exp_le_one_iff.mpr (sub_nonpos.mpr m)),
      sub_eq_add_neg,exp_add,← sum_neg_distrib,exp_sum]
  have z : v.mass (fun x => ∀ i, f (x i) = 0) = (w.mass (fun a => f a = 0))^s := by
    simpa only [prod_const,card_univ,Fintype.card_fin,v,iid] using
      block_mass (fun _ : Fin s => w) (fun _ i => f i = 0)
  have q : v.av (fun x => ∏ i, exp (-f (x i))) = (w.av (fun a => exp (-f a)))^s := by
    simpa only [prod_const,card_univ,Fintype.card_fin,v,iid] using
      block_av (fun _ : Fin s => w) (fun _ i => exp (-f i))
  rw [t,Law.av_sub,Law.av_scale,Law.av_scale,q,← z,Law.mass]
  congr 2
  apply Law.av_congr
  intro x _
  split <;> simp_all only

def oneHit (s : ℕ) (L x : ℝ) :=
  let b := L/(s*x)
  exp L*(1-b+b*exp (-x))^s - (exp L-1)*(1-b)^s

theorem one_hit_mem (hs : 1 ≤ s) (h : 0 < L) (g : L ≤ x) :
    oneHit s L x ∈ iidValues s L := by
  let q := L/(s*x)
  have u := h.trans_le g
  have t : q ≤ 1 := (div_le_one (by positivity)).mpr
    (g.trans (le_mul_of_one_le_left u.le (by exact_mod_cast hs)))
  let w := coin q (by unfold q; positivity) t
  let f (z : Bool) := if z then x else 0
  have n (a) : 0 ≤ f a := by unfold f; split <;> positivity
  have e (i) (_ : 0 < w.p i) (z : 0 < f i) : L ≤ f i := by
    cases i <;> simp [f,g] at *
  refine ⟨Bool,_,w,f,n,?_,?_⟩
  · simp [Law.av,w,coin,f,q]
    field_simp
  rw [full_trial s h.le n e]
  have a : w.mass (fun i => f i = 0) = 1-q := by
    simp [Law.mass,Law.av,w,coin,f,u.ne']
  have b : w.av (fun i => exp (-f i)) = 1-q+q*exp (-x) := by
    simp [Law.av,w,coin,f,add_comm]
  rw [a,b]
  rfl

end FormalResearch.Discrete.Paths.Fan
