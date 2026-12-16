import FormalResearch.Discrete.FanRampFloor

/-!
# Extracting a conditional row law from an arbitrary feasible law

A zero-probability row contributes zero to every tested event.
No assumption of independent leaves is made.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {S : Finset I}

def centerProb (ν : Law (Assignment 2 I V)) (i : I) (v : V) :=
  ν.mass (fun z => z 1 i = v)

def rowLaw (ν : Law (Assignment 2 I V)) (i : I) (v : V) :=
  (restrictLaw ν (fun z => z 1 i = v)).map (fun z => z 0)

def leafTest (S : Finset I) (x : I → V) (z : Assignment 2 I V) := onSet S x (z 0)

def jointTest (i : I) (v : V) (S : Finset I) (x : I → V) (z : Assignment 2 I V) :=
  z 1 i = v ∧ leafTest S x z

theorem center_prob_eq (ν : Law (Assignment 2 I V)) (i : I) (v : V) :
    centerProb ν i v = (ν.map (fun z => z 1 i)).p v :=
  fiber_pos ν _ v

theorem conditional_pin (ν : Law (Assignment 2 I V)) (i : I)
    (v : V) (S : Finset I) (x : I → V) :
    centerProb ν i v * (rowLaw ν i v).mass (onSet S x) = ν.mass (jointTest i v S x) := by
  rw [rowLaw,Law.mass_map,Law.mass,Law.av,mul_sum,Law.mass,Law.av]
  apply sum_congr rfl
  intro z _
  rw [← mul_assoc,centerProb,restricted_atom]
  by_cases a : z 1 i = v <;> simp [a,jointTest,leafTest]

theorem conditional_total (ν : Law (Assignment 2 I V)) (i : I) (S : Finset I) (x : I → V) :
    ∑ v, ν.mass (jointTest i v S x) = ν.mass (leafTest S x) := by
  simp only [Law.mass,Law.av]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases a : leafTest S x z <;> simp [jointTest,a,mul_ite]

theorem conditional_support (r : Rectangle D {i} J)
    (u : ∀ z, 0 < ν.p z → fits D R z) (v : V) (h : 0 < centerProb ν i v) :
    GoodRow J (fun y => hit R y v) (rowLaw ν i v) := by
  intro x hx j hj
  obtain ⟨z,g,rfl⟩ := (restrictLaw ν (fun z => z 1 i = v)).preimage_pos
    (fun z => z 0) x hx
  obtain ⟨b,t⟩ := (restrict_pos h z).mp g
  have a : Repeats D {i} J := fun j k => (r.2.2 j).trans (if_pos k)
  exact t ▸ repeated_valid a R z (u z b) j hj i (mem_singleton_self _)

theorem conditional_fees (r : Rectangle D {i} J) (h : 0 < W)
    (t : AcceptsBudget D p P W ν) (g : S ⊆ J) (x : I → V) :
    W * (P^S.card * ν.mass (leafTest S x)) ≤ leafPrior (p 0) S x ∧
    ∀ v, P*W * (P^S.card * ν.mass (jointTest i v S x)) ≤ (p 1).p v * leafPrior (p 0) S x := by
  have l := t (sides ∅ S) (sides x x)
  rw [active_price_sum r (empty_subset _) g,pin_mass,Fin.prod_univ_two,
    le_inv_mul_iff₀ h] at l
  have b : pin (sides ∅ S) (sides x x) = leafTest S x := by
    funext z
    have ez : z = sides (z 1) (z 0) := by funext a; fin_cases a <;> rfl
    rw [ez,pin_pair]
    simp [onSet,leafTest,sides]
  rw [b] at l
  constructor
  · simpa [sides,leafPrior] using l
  intro v
  have y := t (sides {i} S) (sides (fun _ => v) x)
  rw [active_price_sum r (by exact Subset.rfl) g,pin_mass,Fin.prod_univ_two,
    le_inv_mul_iff₀ h] at y
  have a : pin (sides {i} S) (sides (fun _ => v) x) = jointTest i v S x := by
    funext z
    have ez : z = sides (z 1) (z 0) := by funext a; fin_cases a <;> rfl
    rw [ez,pin_pair]
    simp [onSet,leafTest,jointTest,sides]
  rw [a] at y
  simpa [sides,leafPrior,pow_succ,mul_comm,mul_left_comm,mul_assoc] using y

end FormalResearch.Discrete.Paths.Fan
