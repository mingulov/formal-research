import FormalResearch.Discrete.FanTestLater

/-!
# Weights of the common set and the marker classes

The common fraction is fixed independently of the size of
the label set. One exposed marker suffices for an outside
degree of at least one third.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


omit [DecidableEq I] in
theorem trade_total (h : a₁ ≠ a₂) :
    (∑ j, if inTrade a₁ a₂ j then tagSlots a₁ a₂ j else 0) = markerSize I := by
  rw [← sum_filter]
  have z : univ.filter (inTrade a₁ a₂) = {a₁,a₂} := by ext; simp [inTrade]
  rw [z,sum_pair h]
  simp [tagSlots,inTrade]

omit [DecidableEq I] in
theorem flat_single {X : Type} [Fintype X] (v : X → ℝ) (i : X) :
    (∑ j, if j=i then v j else 0) = v i := by
  rw [sum_eq_single i]
  · simp
  · intro j _ n
    exact if_neg n
  · simp

theorem later_common (h : a₁ ≠ a₂) :
    (tagLater a₁ a₂).mass (inCommon a₁ a₂) = 1/6 := by
  unfold tagLater
  rw [flatLaw_mass (fun i => i=0 ∨ i=1) (inTrade a₁ a₂) _ (fun _ => Iff.rfl)
    (fun _ _ => Iff.rfl),trade_total h]
  rw [← sum_subset (subset_univ ({0,1} : Finset (Fin 6))) (by
    intro i _ z
    exact if_neg (by simpa using z)),sum_pair (by decide : (0 : Fin 6) ≠ 1)]
  rw [if_pos (Or.inl rfl),if_pos (Or.inr rfl)]
  change 1/48 + (7/48-markerSize I) + markerSize I = 1/6
  ring

theorem later_cluster (a b j : I) :
    (tagLater a b).mass (cluster j) = tagSlots a b j := by
  unfold tagLater
  rw [flatLaw_mass (fun _ => False) (fun i => i = j) _ (fun _ => Iff.rfl)
    (fun _ _ => Iff.rfl),flat_single]
  simp

theorem later_marker (a b j : I) (h : ¬inTrade a b j) :
    (tagLater a b).mass (fun y => y = .inl 2 ∨ cluster j y) = 1/3 := by
  unfold tagLater
  rw [flatLaw_mass (fun i => i=2) (fun i => i=j) _ (by simp [cluster]) (by simp [cluster])]
  rw [flat_single,flat_single,tagSlots,if_neg h]
  change 1/3 - markerSize I + markerSize I = 1/3
  ring

theorem later_max (h : a₁ ≠ a₂) :
    (tagLater a₁ a₂).mass (fun y => y = .inl 2 ∨ cluster a₁ y ∨ cluster a₂ y) = 1/3 := by
  unfold tagLater
  rw [flatLaw_mass (fun i => i=2) (inTrade a₁ a₂) _ (by simp [cluster])
    (by simp [cluster,inTrade]),trade_total h]
  rw [flat_single]
  change 1/3 - markerSize I + markerSize I = 1/3
  ring
end FormalResearch.Discrete.Paths.Fan
