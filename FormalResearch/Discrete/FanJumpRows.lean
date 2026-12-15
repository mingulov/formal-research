import FormalResearch.Discrete.FanStepLimits

/-!
# Per-row limits from both mixed and unmixed pins

The effective number of rows is the sum of clipped earlier weights.
Tiny earlier atoms, however numerous, do not all count in full.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}

def tagWeight (p : Fin 2 → Law V) (P : ℝ) (v : V) :=
  min 1 ((p 1).p v / P)

def tagCount (p : Fin 2 → Law V) (P : ℝ) := ∑ v, tagWeight p P v

def tagRatio (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (v : V) :=
  min 1 (rowMass p R v/P)

def onRow (R : (Fin 2 → V) → Prop) (J : Finset I) (v : V) (z : Assignment 2 I V) :=
  ∀ j ∈ J, hit R (z 0 j) v

theorem on_row_prior (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (J : Finset I) (v : V) :
    (Paths.prior p).mass (onRow R J v) = rowMass p R v ^ J.card := by
  let f (j : I) (w : V) := j ∈ J → hit R w v
  have a : (iid I (p 0)).mass (fun y => ∀ j ∈ J, hit R (y j) v) = rowMass p R v ^ J.card := by
    refine (block_mass (fun _ : I => p 0) f).trans ?_
    rw [← prod_subset (subset_univ J) (f:=fun i => (p 0).mass (f i)) ?_,← prod_const]
    · apply prod_congr rfl
      intro i hi
      simp only [f,hi,true_implies]
      rfl
    intro i _ h
    simp [f,h,Law.mass,Law.av_const]
  rw [prior_average,← a]
  exact Law.av_const (iid I (p 1)) ((iid I (p 0)).mass (fun y => ∀ j ∈ J, hit R (y j) v))

theorem tag_later (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W)
    (u : ∀ z, 0 < ν.p z → fits D R z) (t : AcceptsBudget D p P W ν) (v : V) :
    W * (ν.map (fun z => z 1 i)).p v ≤ (rowMass p R v/P)^J.card := by
  have g : Repeats D {i} J := fun j k => (r.2.2 j).trans (if_pos k)
  have f : (ν.map (fun z => z 1 i)).p v ≤ ν.mass (onRow R J v) := by
    rw [← Law.mass_single,Law.mass_map,Law.mass,Law.mass]
    apply av_support_le
    intro z hz
    by_cases b : z 1 i = v
    · have a : onRow R J v z := fun j hj => b ▸ repeated_valid g R z (u z hz) j hj i
        (mem_singleton_self _)
      simp [a,b]
    simp only [b,ite_false]
    split <;> norm_num
  have l := event_compare ν (Paths.prior p) (sides ∅ J) (t _) (onRow R J v)
    (fun z x hx => by
      exact ⟨fun a j hj => by rw [← hx 0 j hj]; exact a j hj,
        fun a j hj => by rw [hx 0 j hj]; exact a j hj⟩)
  have a : Paths.price (paths D) (sides ∅ J) = J.card := by
    rw [active_price_sum r (empty_subset _) (by exact Subset.rfl)]
    exact Nat.add_zero _
  rw [a,on_row_prior,le_inv_mul_iff₀ h] at l
  refine (mul_le_mul_of_nonneg_left f h.le).trans ?_
  rw [div_pow,le_div_iff₀ (pow_pos hp _)]
  rwa [mul_assoc,mul_comm (ν.mass _)]

theorem tag_earlier (r : Rectangle D {i} J) (hp : 0 < P) (h : 0 < W)
    (t : AcceptsBudget D p P W ν) (v : V) :
    W * (ν.map (fun z => z 1 i)).p v ≤ (p 1).p v/P := by
  have l := event_compare ν (Paths.prior p) (sides {i} ∅) (t _) (fun z => z 1 i = v)
    (fun z x hx => by rw [hx 1 i (mem_singleton_self _)])
  have a : Paths.price (paths D) (sides {i} ∅) = 1 := by
    rw [active_price_sum r (by exact Subset.rfl) (empty_subset _)]
    exact (zero_add _).trans (card_singleton _)
  have b : (Paths.prior p).mass (fun z : Assignment 2 I V => z 1 i = v) = (p 1).p v :=
    (first_marginal p (fun x : I → V => x i = v)).trans
      ((iid_slot _ _ (fun x => x = v)).trans (Law.mass_single _ _))
  rw [a,pow_one,b,le_inv_mul_iff₀ h] at l
  rw [← Law.mass_single,Law.mass_map,le_div_iff₀ hp,mul_assoc,mul_comm (ν.mass _)]
  exact l

end FormalResearch.Discrete.Paths.Fan
