import FormalResearch.Discrete.FanStepTransfer

/-!
# The mass of each individual row is constrained

Use the full mixed pin on this row, including all its leaves.
The bound is strongest below the global density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)}

def fixedRow (R : (Fin 2 → V) → Prop) (i : I) (J : Finset I) (v : V)
    (z : Assignment 2 I V) := z 1 i = v ∧ repeated R {i} J z

theorem fixed_row_mass (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (i : I)
    (J : Finset I) (v : V) :
    (Paths.prior p).mass (fixedRow R i J v) =
      (p 1).p v * rowMass p R v ^ J.card := by
  rw [prior_average]
  have t := iid_slot_average (p 1) i (fun x => if x = v then rowMass p R v ^ J.card else 0)
  conv_rhs at t => unfold Law.av
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at t
  refine Eq.trans ?_ t
  apply Law.av_congr
  intro x _
  change (iid I (p 0)).mass (fun y => x i = v ∧ repeated R {i} J (sides x y)) = _
  by_cases b : x i = v
  · have e : volume p R {i} x = rowMass p R v := by
      unfold volume rowMass
      congr 1
      funext a
      simp [common,b]
    simp only [b,true_and,ite_true,repeated_slice,e]
  simp [b,Law.mass,Law.av_const]

theorem retained_row (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W)
    (u : ∀ z, 0 < ν.p z → fits D R z) (t : AcceptsBudget D p P W ν) (v : V) :
    P*W * (ν.map (fun z => z 1 i)).p v ≤ (p 1).p v * (rowMass p R v/P)^J.card := by
  have g : Repeats D {i} J := fun j k => (r.2.2 j).trans (if_pos k)
  have f : ν.mass (fixedRow R i J v) = (ν.map (fun z => z 1 i)).p v := by
    rw [← Law.mass_single,Law.mass_map,Law.mass,Law.mass]
    apply ν.av_congr
    intro z hz
    simp only [fixedRow,repeated_valid g R z (u z hz),and_true]
  have l := event_compare ν (Paths.prior p) (sides {i} J) (t _) (fixedRow R i J v)
    (fun z x hx => and_congr (by rw [hx 1 i (mem_singleton_self _)])
      (repeated_local _ _ _ z x hx))
  have a : Paths.price (paths D) (sides {i} J) = J.card + 1 := by
    rw [active_price_sum r (by exact Subset.rfl) (by exact Subset.rfl)]
    change J.card + ({i}:Finset I).card = _
    rw [card_singleton]
  rw [a,pow_succ,f,fixed_row_mass,le_inv_mul_iff₀ h] at l
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _)]
  exact (show P*W * (ν.map (fun z => z 1 i)).p v * P^J.card =
    W * (P ^ J.card * P * (ν.map (fun z => z 1 i)).p v) by ring).trans_le l

def lowSum (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (d : ℕ) :=
  lowMoment (lowWeight (p 1) (rowMass p R) P) (rowMass p R) d P

theorem discarded_mass (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W)
    (u : ∀ z, 0 < ν.p z → fits D R z) (t : AcceptsBudget D p P W ν) :
    P*W * (1-ν.av (stepKeep p R P i)) ≤ lowSum p R P J.card - lowSum p R P (J.card+1) := by
  let μ := ν.map (fun z => z 1 i)
  have z : 1-ν.av (stepKeep p R P i) = μ.av (fun v => 1-min 1 (rowMass p R v/P)) := by
    rw [Law.av_sub,Law.av_const,Law.av_map]
    rfl
  rw [z,Law.av,mul_sum,lowSum,lowSum,lowMoment,lowMoment,← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  rw [← mul_assoc,lowWeight,pow_succ]
  by_cases a : rowMass p R v < P
  · rw [if_pos a,min_eq_right ((div_le_one hp).mpr a.le)]
    refine (mul_le_mul_of_nonneg_right (retained_row r hp h u t v)
      (sub_nonneg.mpr ((div_le_one hp).mpr a.le))).trans_eq ?_
    ring
  rw [if_neg a,min_eq_left ((one_le_div hp).mpr (le_of_not_gt a))]
  simp

end FormalResearch.Discrete.Paths.Fan
