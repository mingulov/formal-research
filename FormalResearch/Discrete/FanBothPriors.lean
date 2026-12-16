import FormalResearch.Discrete.FanStarRigidity

/-!
# Prescribing both letter laws

An extremizer with two prescribed laws may use many distinct
lower neighborhoods. Existence asks only for two subset masses.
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


def HasSubset (w : Law V) (x : ℝ) := ∃ S : Finset V, subsetLaw w S = x

def cutOR (S T : Finset V) (z : Fin 2 → V) := z 1 ∈ S ∨ z 0 ∈ T

theorem predicate_subset (w : Law V) (F : V → Prop) : HasSubset w (w.mass F) := by
  refine ⟨univ.filter F,?_⟩
  simp [subsetLaw]

theorem two_subsets (hp : 0 < P) (pl : P < 1) (ul : u ≤ 1) (e : Paths.density p R = P)
    (t : TwoDegrees p R (P*u)) :
    HasSubset (p 1) (universalShare P u) ∧ HasSubset (p 0) (P*u) := by
  constructor
  · rw [← universal_rows hp pl ul e t]
    exact predicate_subset _ _
  obtain ⟨i,hi⟩ := (rejected pl e).exists_pos
  change 0 < (p 1).p i*((1-rowMass p R i)/(1-P)) at hi
  have n := pos_of_mul_pos_right hi ((p 1).nn i)
  have f := pos_of_mul_pos_left hi n.le
  have g : rowMass p R i = P*u := (t i f).resolve_left (by intro h; simp [h] at n)
  rw [← g]
  exact predicate_subset _ _

theorem cutOR_degrees (w β : Law V) (S T : Finset V) (i : V) :
    rowMass (sides w β) (cutOR S T) i = if i ∈ S then 1 else subsetLaw β T := by
  change β.mass (fun y => i ∈ S ∨ y ∈ T) = _
  split
  next v => simp [v,Law.mass,Law.av_const]
  next v => simp [v,subsetLaw]

theorem cutOR_density (w β : Law V) (S T : Finset V) :
    Paths.density (sides w β) (cutOR S T) =
      subsetLaw w S + (1-subsetLaw w S)*subsetLaw β T := by
  rw [← row_mean]
  change w.av (rowMass (sides w β) (cutOR S T)) = _
  have g : w.av (rowMass (sides w β) (cutOR S T)) =
      w.av (fun i => subsetLaw β T + (1-subsetLaw β T)*(if i ∈ S then 1 else 0)) := by
    apply Law.av_congr
    intro i _
    rw [cutOR_degrees]
    split <;> ring
  rw [g,Law.av_add,Law.av_const,Law.av_scale]
  have b : w.av (fun i => if i ∈ S then 1 else 0) = subsetLaw w S := by
    unfold subsetLaw Law.mass
    apply Law.av_congr
    intro i _
    by_cases h : i ∈ S <;> simp [h]
  rw [b]
  ring

theorem two_degrees_iff (hp : 0 < P) (pl : P < 1) (un : 0 ≤ u) (ul : u ≤ 1) :
    (∃ R : (Fin 2 → V) → Prop, Paths.density (sides w β) R = P ∧
        TwoDegrees (sides w β) R (P*u)) ↔
      HasSubset w (universalShare P u) ∧ HasSubset β (P*u) := by
  constructor
  · rintro ⟨R,e,t⟩
    exact two_subsets hp pl ul e t
  rintro ⟨⟨S,h⟩,⟨T,k⟩⟩
  refine ⟨cutOR S T,?_,?_⟩
  · rw [cutOR_density,h,k]
    exact (share_spec hp pl un ul).2.2
  intro i _
  rw [cutOR_degrees,k]
  split <;> simp
end FormalResearch.Discrete.Paths.Fan
