import FormalResearch.Discrete.FanTestWeights

/-!
# Explicit later prior for a fixed fork density

Reserve a total mass 1/6 for the common letters. The two
trade classes each get half a marker. A base of mass one
third less a marker will be used to distinguish row types.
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


def markerSize (I : Type) [Fintype I] := 1/(24*((Fintype.card I:ℝ)+1))

def tagSlots (a b j : I) := if inTrade a b j then markerSize I / 2 else markerSize I

omit [DecidableEq I] in
theorem marker_bounds (I : Type) [Fintype I] :
    0 < markerSize I ∧ markerSize I ≤ 1/24 ∧ (Fintype.card I:ℝ)*markerSize I ≤ 1/24 := by
  unfold markerSize
  refine ⟨by positivity,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

omit [DecidableEq I] in
theorem tagSlots_pos (a b i : I) : 0 < tagSlots a b i := by
  have t := (marker_bounds I).1
  unfold tagSlots; split <;> positivity

omit [DecidableEq I] in
theorem tagSlots_total (a b : I) : ∑ i, tagSlots a b i ≤ 1/24 := by
  refine le_trans (sum_le_card_nsmul _ _ (markerSize I) ?_) ?_
  · intro j _
    unfold tagSlots
    split
    · exact half_le_self (marker_bounds I).1.le
    exact le_rfl
  rw [card_univ,nsmul_eq_mul]
  exact (marker_bounds I).2.2

def tagLater (a b : I) : Law (TestLetter I) :=
  let t := markerSize I
  let v := sixWeights (1/48) (7/48-t) (1/3-t) (1/2+2*t-∑ i, tagSlots a b i) 0 0
  flatLaw v (tagSlots a b) (by
    obtain ⟨r,s,_⟩ := marker_bounds I
    have u := tagSlots_total a b
    intro i
    fin_cases i <;> simp [v,sixWeights,t] <;> linarith) (fun i => (tagSlots_pos a b i).le)
    (by unfold v; rw [six_total]; ring)

theorem later_flat (a b : I) : FlatTags (tagLater a b) := fun _ _ _ => rfl

theorem later_pos (a b j : I) (x : EvenTag I) : 0 < (tagLater a b).p (.inr (j,x)) :=
  div_pos (tagSlots_pos a b j) (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩))
end FormalResearch.Discrete.Paths.Fan
