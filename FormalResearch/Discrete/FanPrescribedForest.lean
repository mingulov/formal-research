import FormalResearch.Discrete.FanSubsetOR

/-!
# A single subset for every component

The mass of the selected subset simultaneously controls all
branching degrees. A degree-one or isolated site has unit cost.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def selectedPoint (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :=
  remainingPoint P (selectedMass (p 1) (degrees (p 0) (fun v y => hit R y v)) P)

theorem at_selected (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (hp : 0 < P) (pl : P < 1) :
    selectedPoint p R P ∈ Set.Icc (0:ℝ) 1 ∧
    ∃ S : Finset V, subsetLaw (p 1) S < P ∧
      remainingPoint P (subsetLaw (p 1) S) = selectedPoint p R P := by
  obtain ⟨an,al,S,s⟩ := selected_spec (p 1) (degrees (p 0) (fun v y => hit R y v)) hp
  refine ⟨(remaining_spec hp pl an al).1,S,?_,?_⟩
  · exact s.trans_lt al
  · exact congrArg (remainingPoint P) s

theorem each_prescribed (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (i : I) :
    Atomic (crop D (children D i)) p R
      (orValue (children D i).card P (selectedPoint p R P))⁻¹ := by
  by_cases k : 2 ≤ (children D i).card
  · have u := (at_selected p R hp pl).1
    have t : (p 1).av (degrees (p 0) (fun v y => hit R y v)) = P := (row_mean p R).trans e
    exact star_prepaid (branch_rect g (card_pos.mp (by omega))) hp pl
      (orValue_pos _ hp pl u.1 u.2) e (prescribed_prepaid k hp pl t)
  rw [orValue,if_neg k,inv_one]
  apply unit_law _ p R (by rwa [e])
  intro a b _
  exact card_le_one_iff.mp (by omega : (children D i).card ≤ 1) a.property b.property

theorem prescribed_forest (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    Atomic D p R (forestValue D P (selectedPoint p R P))⁻¹ := by
  obtain ⟨ν,s,k⟩ := paste_from g hp pl e (each_prescribed g hp pl e) univ
  refine ⟨ν,fun z hz u => s z hz u (mem_univ _),?_⟩
  intro T x
  simpa only [e,prod_inv_distrib,forestValue] using k T x

def FixedEarlier (D : Pattern 2 I E) (w : Law V) (P C : ℝ) :=
  ∀ (β : Law V) (R : (Fin 2 → V) → Prop),
    Paths.density (sides w β) R = P → Atomic D (sides w β) R C

def subsetPrice (D : Pattern 2 I E) (w : Law V) (P : ℝ) (S : Finset V) :=
  (forestValue D P (remainingPoint P (subsetLaw w S)))⁻¹

theorem fixed_earlier_iff [Nontrivial V] (g : DisjointStars D) (hp : 0 < P) (pl : P < 1) :
    FixedEarlier D w P C ↔ ∀ S : Finset V, subsetLaw w S < P → subsetPrice D w P S ≤ C := by
  constructor
  · intro h S k
    obtain ⟨β,t,_,_,e,f⟩ := prescribed_witness g hp pl k
    exact f C (h β (subsetOR S t) e)
  intro h β R e
  obtain ⟨S,k,u⟩ := (at_selected (sides w β) R hp pl).2
  apply enlarge (prescribed_forest g hp pl e)
  rw [← u]
  exact h S k
end FormalResearch.Discrete.Paths.Fan
