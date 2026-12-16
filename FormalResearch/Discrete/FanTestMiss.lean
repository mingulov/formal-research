import FormalResearch.Discrete.FanTestOwners

/-!
# Charging a common word to a single available row

Pin the ordinary row as well as a missed common word. When
the ordinary row has mass below p, this costs strictly less
than the full later-only pin for this word.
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

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}


def offWord (F : V → Prop) (J : Finset I) (x y : I → V) :=
  acceptsPin F J y ∧ ¬onSet J x y

theorem off_prior (β : Law V) (x : I → V) (h : acceptsPin F J x) :
    (iid I β).mass (offWord F J x) = β.mass F ^ J.card - leafPrior β J x := by
  have b : (iid I β).mass (onSet J x) = leafPrior β J x := onSet_prob _ _ _
  rw [← accepts_iid,← b,Law.mass,Law.mass,Law.mass,← Law.av_sub]
  apply Law.av_congr
  intro y _
  by_cases u : onSet J x y
  · have t : acceptsPin F J y := fun i hi => by rw [u i hi]; exact h i hi
    simp [offWord,t,u]
  simp [offWord,u]

theorem off_costs (r : Rectangle D {i} J) (e : Paths.density p R = P)
    (w : ∀ T z, Paths.density p R ^ Paths.price (paths D) T * ν.mass (pin T z) ≤
      1*(Paths.prior p).mass (pin T z)) (v : V) (x : I → V) (h : acceptsPin F J x) :
    P^J.card * ν.mass (fun z => offWord F J x (z 0)) ≤ ((p 0).mass F)^J.card - leafPrior (p 0) J x ∧
    P^(J.card+1) * ν.mass (fun z => z 1 i = v ∧ onSet J x (z 0)) ≤
      (p 1).p v * leafPrior (p 0) J x := by
  have b := event_compare ν (Paths.prior p) (sides ∅ J) (w _) (fun z => offWord F J x (z 0))
    (fun z y t => by
      have l : ∀ j ∈ J, y 0 j = z 0 j := t 0
      simp +contextual [offWord,acceptsPin,onSet,l])
  have c := event_compare ν (Paths.prior p) (sides {i} J) (w _)
    (fun z => z 1 i = v ∧ onSet J x (z 0)) (fun z y t => by
      have l : ∀ j ∈ J, y 0 j = z 0 j := t 0
      rw [t 1 i (mem_singleton_self _)]
      simp +contextual [onSet,l])
  have m (U S : Finset I) : Paths.price (paths D) (sides U S) =
      (S ∩ J).card + (U ∩ {i}).card := by
    rw [Paths.price,Fin.sum_univ_two,rect_right r,rect_left r,card_singleton,one_mul]
    rfl
  have bp : (Paths.prior p).mass (fun z => offWord F J x (z 0)) =
      ((p 0).mass F)^J.card - leafPrior (p 0) J x := by
    rw [prior_average]
    change (iid I (p 1)).av (fun _ => (iid I (p 0)).mass (offWord F J x)) = _
    rw [Law.av_const,off_prior _ x h]
  have k : (iid I (p 0)).mass (onSet J x) = leafPrior (p 0) J x := onSet_prob _ _ _
  rw [e,m,bp] at b
  rw [e,m,center_prior,k] at c
  simpa using And.intro b c
end FormalResearch.Discrete.Paths.Fan
