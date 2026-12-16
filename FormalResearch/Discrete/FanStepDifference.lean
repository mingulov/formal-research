import FormalResearch.Discrete.FanStepRow

/-!
# A discrete derivative for the optimal inverse price

The mixed-pin cover need not be exact on either instance. Its
decrease nevertheless bounds the decrease of the actual optimum,
without any regularity or overlap assumption.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)}
variable {d k : ℕ}

theorem extend_difference (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (h : 0 < W) (e : Paths.density p R = P)
    (t : Atomic (crop D J) p R W⁻¹) :
    P * (W - instanceRetention D p R) ≤ lowSum p R P J.card - lowSum p R P (J.card+1) := by
  obtain ⟨ν,v,b⟩ := t
  rw [e] at b
  have a := discarded_mass (smaller_star r g) hp h v b
  have m := extension_retention r g hj hp h e v b
  linarith only [a,mul_le_mul_of_nonneg_left m hp.le]

theorem star_step (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    P * (starMass d p R - starMass (d+1) p R) ≤ lowSum p R P d - lowSum p R P (d+1) := by
  let D := starCopies 1 (d+1)
  let i : Fin 1 ⊕ Fin 1 × Fin (d+1) := Sum.inl 0
  let K := children D i
  have r : Rectangle D {i} K := Fan.one_copy (show 0 < d+1 by omega)
  obtain ⟨j,hj⟩ := r.2.1
  let J := K.erase j
  have s : Rectangle D {i} (insert j J) := by unfold J; rwa [insert_erase hj]
  have z : J.card = d := by rw [show J = K.erase j by rfl,card_erase_of_mem hj,
    show K.card = d+1 from copies_active (0:Fin 1) (d+1),Nat.add_sub_cancel]
  have g : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨w,_,v⟩ := single_price hd hp pl e
  have a := star_mono (Fan.one_copy (by omega : 0 < d)) (smaller_star s g)
    (by rw [copies_active,z]) (hp.trans_eq e.symm) v
  have m := extend_difference s g (notMem_erase _ _) hp w e a
  rw [z] at m
  exact m

theorem star_difference (hd : 2 ≤ d) (hk : d ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    0 ≤ P * (starMass d p R - starMass k p R) ∧
    P * (starMass d p R - starMass k p R) ≤ lowSum p R P d - lowSum p R P k := by
  constructor
  · obtain ⟨u,_,t⟩ := single_price (hd.trans hk) hp pl e
    have m := star_mono (Fan.one_copy (by omega : 0 < k)) (Fan.one_copy (by omega : 0 < d))
      (by rw [copies_active,copies_active]; exact hk) (hp.trans_eq e.symm) t
    exact mul_nonneg hp.le (sub_nonneg.mpr (inverse_feasible u m))
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k h ih => linarith only [ih,star_step (hd.trans h) hp pl e]

end FormalResearch.Discrete.Paths.Fan
