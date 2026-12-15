import FormalResearch.Discrete.FanMarginEvent

/-!
# A three-event cover for the aligned pair

Observe the universal center, the common leaf word, or the
exceptional row together with its escaping word. Pins can have
different costs, and the events need not be disjoint.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}


theorem three_costs (r : Rectangle D {i} J) (e : Paths.density p R = P)
    (w : ∀ T z, Paths.density p R ^ Paths.price (paths D) T * ν.mass (pin T z) ≤
      C*(Paths.prior p).mass (pin T z)) (v u : V) (H F : V → Prop) :
    P * ν.mass (fun z => z 1 i = v) ≤ C * (p 1).p v ∧
    P^J.card * ν.mass (fun z => acceptsPin F J (z 0)) ≤ C * ((p 0).mass F)^J.card ∧
    P^(J.card+1) * ν.mass (fun z => z 1 i = u ∧ escapes J H F (z 0)) ≤
      C * ((p 1).p u * (((p 0).mass H)^J.card - ((p 0).mass (fun y => H y ∧ F y))^J.card)) := by
  have a := event_compare ν (Paths.prior p) (sides {i} ∅) (w _) (fun z => z 1 i = v)
    (fun z x h => by rw [h 1 i (mem_singleton_self _)])
  have b := event_compare ν (Paths.prior p) (sides ∅ J) (w _) (fun z => acceptsPin F J (z 0))
    (fun z x h => by
      have l : ∀ j ∈ J, x 0 j = z 0 j := h 0
      simp +contextual [acceptsPin,l])
  have c := event_compare ν (Paths.prior p) (sides {i} J) (w _)
    (fun z => z 1 i = u ∧ escapes J H F (z 0)) (fun z x h => by
      have l : ∀ j ∈ J, x 0 j = z 0 j := h 0
      rw [h 1 i (mem_singleton_self _)]
      simp +contextual [escapes,acceptsPin,l])
  have m (U S : Finset I) : Paths.price (paths D) (sides U S) =
      (S ∩ J).card + (U ∩ {i}).card := by
    rw [Paths.price,Fin.sum_univ_two,rect_right r,rect_left r,card_singleton,one_mul]
    rfl
  have ap : (Paths.prior p).mass (fun z => z 1 i = v) = (p 1).p v := by
    simpa [Law.mass,Law.av_const] using center_prior p i v (fun _ => True)
  have bp : (Paths.prior p).mass (fun z => acceptsPin F J (z 0)) = ((p 0).mass F)^J.card := by
    rw [prior_average]
    change (iid I (p 1)).av (fun _ => (iid I (p 0)).mass (acceptsPin F J)) = _
    rw [Law.av_const,accepts_iid]
  rw [e,m,ap] at a
  rw [e,m,bp] at b
  rw [e,m,center_prior,escape_iid] at c
  simpa using And.intro a (And.intro b c)
end FormalResearch.Discrete.Paths.Fan
