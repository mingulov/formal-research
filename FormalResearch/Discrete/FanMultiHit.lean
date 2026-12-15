import FormalResearch.Discrete.FanHitBarrier

/-!
# Single positive jumps above the threshold cannot always be optimal

When the total mean is at least 24s, a two-point law with a
smaller positive jump beats every one-hit formula. Only the event
that every draw hits is needed for this strict comparison.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem many_hit_trial (hs : 2 ≤ s) (h : 24*(s:ℝ) ≤ L) :
    iidValue s L < 7/32 := by
  have sp : (0:ℝ) < s := by positivity
  have l : 0 < L := by linarith
  let b := L/(L+4)
  have p : 0 < b := div_pos l (by positivity)
  have u : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have high : 5/6 < b^s := by
    have e : (s:ℝ)*(1-b) < 1/6 := by
      rw [show 1-b = 4/(L+4) by unfold b; field_simp; ring,
        ← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith only [e,(at_least_one_trial s p.le u).2]
  let w := coin b p.le u
  let f (z : Bool) := if z then (L+4)/s else 0
  have n (a) : 0 ≤ f a := by unfold f; split <;> positivity
  have m : s*w.av f = L := by
    simp [Law.av,w,coin,f,b]
    field_simp
  have t : exp (-(4:ℝ)) ≤ 1/16 := by
    have a := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+1 by norm_num) (add_one_le_exp 1) 4
    rw [← exp_nat_mul] at a
    norm_num at a
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) a
  let v := iid (Fin s) w
  let G (x : Fin s → Bool) := ∀ i, x i = true
  have z : v.mass G = b^s := by
    have k : w.mass (fun i => i = true) = b := w.mass_single true
    have a := block_mass (fun _ : Fin s => w) (fun _ i => i = true)
    simp only [k,prod_const,card_univ,Fintype.card_fin] at a
    exact a
  have k : trialValue s L w f ≤ v.av (fun x =>
      1-15/16 * (if G x then (1:ℝ) else 0)) := by
    apply Law.av_le
    intro x
    by_cases g : G x
    · have e : (∑ i, f (x i)) = L+4 := by
        unfold G at g
        simp only [g,f,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_div_cancel₀ _ sp.ne']
      rw [if_pos g,e,payoff,show L-(L+4) = -(4:ℝ) by ring]
      exact (min_le_right _ _).trans (by linarith only [t])
    rw [if_neg g,mul_zero,sub_zero]
    exact min_le_left _ _
  rw [Law.av_sub,Law.av_const,Law.av_scale] at k
  have y : v.av (fun x => if G x then (1:ℝ) else 0) = v.mass G := by
    unfold Law.mass
    apply Law.av_congr
    intro x _
    by_cases g : G x <;> simp [g]
  rw [y,z] at k
  exact (iid_test n m).trans_lt (by linarith only [k,high])

theorem not_one_hit (hs : 2 ≤ s) (h : 24*(s:ℝ) ≤ L) (g : L ≤ x) :
    iidValue s L + 1/32 < oneHit s L x := by
  have l : 0 < L := lt_of_lt_of_le (by positivity) h
  linarith only [many_hit_trial hs h,single_hit_barrier hs l g]

end FormalResearch.Discrete.Paths.Fan
