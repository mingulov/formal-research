import FormalResearch.Discrete.FanSliceOffer

/-!
# A cover by high centers and one common low support

The high centers can have different sets of neighbors. Only the
total mass of the union of the low neighborhoods enters this test.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b c x y : ℝ}
variable {I E : Type} [Fintype I] [DecidableEq I]
variable {J : Finset I} {L : Pattern 2 I E} {i : I}
variable {β : Law V} {G : V → V → Prop}

theorem slice_cover (r : Rectangle L {i} J) (hp : 0 < P) (h : 0 < W)
    {ν : Law (Assignment 2 I V)}
    (u : ∀ z, 0 < ν.p z → fits L R z) (t : AcceptsBudget L p P W ν)
    (v : V) (w : ∀ j, rowMass p R j < P → ∀ y, hit R y j → hit R y v) :
    W ≤ surviving p R P / P + (rowMass p R v/P)^J.card := by
  let A (z : Assignment 2 I V) := P ≤ rowMass p R (z 1 i)
  have f : Fan.Repeats L {i} J := fun j k => (r.2.2 j).trans (if_pos k)
  have b := fit_cover ν A (onRow R J v) (by
    intro z hz
    rcases le_or_gt P (rowMass p R (z 1 i)) with l|l
    · exact Or.inl l
    exact Or.inr fun j hj => w _ l _ (repeated_valid f R z (u z hz) j hj i (mem_singleton_self _)))
  have g : W * ν.mass A ≤ surviving p R P / P := by
    have j := event_compare ν (Paths.prior p) (sides {i} ∅) (t _) A
      (fun z x hx => by unfold A; rw [hx 1 i (mem_singleton_self _)])
    have c : Paths.price (paths L) (sides {i} ∅) = 1 := by
      rw [active_price_sum r (by exact Subset.rfl) (empty_subset _)]
      exact (zero_add _).trans (card_singleton _)
    have a : (Paths.prior p).mass A = surviving p R P := by
      rw [surviving_event]
      exact (first_marginal p (fun x : I → V => P ≤ rowMass p R (x i))).trans
        (iid_slot _ _ (fun x => P ≤ rowMass p R x))
    rw [c,pow_one,a,le_inv_mul_iff₀ h] at j
    rw [le_div_iff₀ hp,mul_assoc,mul_comm (ν.mass _)]
    exact j
  have l := event_compare ν (Paths.prior p) (sides ∅ J) (t _) (onRow R J v)
    (fun z x hx => by
      exact ⟨fun a j hj => by rw [← hx 0 j hj]; exact a j hj,
        fun a j hj => by rw [hx 0 j hj]; exact a j hj⟩)
  have a : Paths.price (paths L) (sides ∅ J) = J.card := by
    rw [active_price_sum r (empty_subset _) (by exact Subset.rfl)]
    exact Nat.add_zero _
  rw [a,on_row_prior,le_inv_mul_iff₀ h] at l
  have o : W * ν.mass (onRow R J v) ≤ (rowMass p R v/P)^J.card := by
    rw [div_pow,le_div_iff₀ (pow_pos hp _),mul_assoc,mul_comm (ν.mass _)]
    exact l
  exact (le_mul_of_one_le_right h.le b).trans (by rw [mul_add]; exact add_le_add g o)

end FormalResearch.Discrete.Paths.Fan
