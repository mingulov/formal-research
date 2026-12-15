import FormalResearch.Discrete.FanWideFlow

/-!
# A complete trace and a final refill

Start with any optimum on the smaller star, extending through
inactive coordinates of the larger one. Only the last law pays
the refill discount.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {x : V → ℝ} {h : ℕ}

theorem flow_start (r : Rectangle D {i} J) (c : J.card = d)
    (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    ∃ x W ν, WideStart p R P d x ∧ WideFlow D i p R P x 0 W ν := by
  obtain ⟨w,_,v⟩ := single_price hd hp pl e
  obtain ⟨μ,u,t⟩ := star_mono (Fan.one_copy (by omega : 0 < d)) r
    (by rw [copies_active,c]) (hp.trans_eq e.symm) v
  rw [e] at t
  let x (v : V) := starMass d p R * centerProb μ i v
  refine ⟨x,starMass d p R,μ,⟨?_,?_,?_,?_⟩,⟨w,u,t,fun v => by simp [x]⟩⟩
  · intro j
    exact mul_nonneg w.le (Law.mass_nonneg _ _)
  · simp only [x,← mul_sum,center_prob_eq,Law.total,mul_one]
  · intro j
    rw [show x j = starMass d p R * centerProb μ i j from rfl,center_prob_eq]
    exact tag_earlier r hp w t j
  intro j
  have a := tag_clipped r hp w (star_copy_value hd hp pl e).2.1 u t j
  rw [c] at a
  rw [show x j = starMass d p R * centerProb μ i j from rfl,center_prob_eq]
  exact a.trans (mul_le_of_le_one_left (pow_nonneg (wide_nonneg p R hp _) _) (min_le_left _ _))

theorem flow_many (r : Rectangle D {i} J) (c : J.card = d+h)
    (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    ∃ x W ν, WideStart p R P d x ∧ WideFlow D i p R P x h W ν := by
  induction h generalizing E J with
  | zero => exact flow_start r c hd hp pl e
  | succ h ih =>
    obtain ⟨j,hj⟩ := r.2.1
    let K := J.erase j
    have q : K.card = d+h := by rw [show K = J.erase j by rfl,card_erase_of_mem hj,c]; omega
    have g : K.Nonempty := card_pos.mp (by omega)
    have m : Rectangle D {i} (insert j K) := by unfold K; rwa [insert_erase hj]
    obtain ⟨x,W,μ,s,a⟩ := ih (smaller_star m g) q
    exact ⟨x,_,_,s,flow_step m g (notMem_erase _ _) hd hp s a⟩

def wideLow (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :=
  univ.filter (fun v => rowMass p R v < P)

theorem flow_refill (r : Rectangle D {i} J) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (a : WideFlow D i p R P x h W ν)
    (y : surviving p R P < P) :
    let A := baseShare p R P
    A+(1-A)*∑ v ∈ wideLow p R P, x v * tagRatio p R P v ^ h ≤
      instanceRetention D p R := by
  intro A
  obtain ⟨z,l⟩ := base_bounds hp e
  have f : P*A = surviving p R P := by
    unfold A baseShare
    rw [min_eq_right ((div_le_one hp).mpr y.le),mul_div_cancel₀ _ hp.ne']
  have m := restore_prepaid r hp a.pos a.valid a.pay z.le l f
  have j := add_pos_of_pos_of_nonneg z (mul_nonneg (mul_nonneg (sub_nonneg.mpr l) a.pos.le)
    (show 0 ≤ lowShare p R P i ν by
      apply sum_nonneg
      intro v _
      split
      · exact Law.mass_nonneg _ _
      exact le_rfl))
  have b := inverse_feasible j (star_prepaid r hp pl j e m)
  rw [mul_assoc (1-baseShare p R P),lowShare,mul_sum] at b
  simp only [mul_ite,mul_zero,a.tracked] at b
  rw [wideLow,sum_filter]
  exact b

end FormalResearch.Discrete.Paths.Fan
