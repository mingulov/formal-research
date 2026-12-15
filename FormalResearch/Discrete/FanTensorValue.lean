import FormalResearch.Discrete.FanCapCompact

/-!
# Exact price for the given relation, not the worst case

Every component minimum exists and their product is attained.
When each branching degree passes its scalar switch, this gives
an explicit product formula in the ordered row masses.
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


theorem instance_tensor (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    ∃ cost : I → ℝ, (∀ i c, Atomic (crop D (children D i)) p R c ↔ cost i ≤ c) ∧
      ∀ C, Atomic D p R C ↔ (∏ i, cost i) ≤ C := by
  choose cost h using fun i => atomic_min (each_star g hp pl e i)
  exact ⟨cost,h,fun _ => atomic_tensor_iff g hp pl e h⟩

def rowFactor (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (d : ℕ) :=
  if 2 ≤ d then (rowValue p R P d)⁻¹ else 1

def forestSwitch (D : Pattern 2 I E) (P : ℝ) :=
  ∀ i, 2 ≤ (children D i).card → FullMixed (children D i).card P

theorem forest_by_rows (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (f : forestSwitch D P) (e : Paths.density p R = P) :
    Atomic D p R C ↔ (∏ i, rowFactor p R P (children D i).card) ≤ C := by
  apply atomic_tensor_iff g hp pl e
  intro i c
  rw [rowFactor]
  split
  · rename_i h
    exact clipped_exact (branch_rect g (card_pos.mp (by omega))) h hp pl (f i h) e
  rename_i h
  have t := each_star g hp pl e i
  rw [floor_small pl e h,inv_one] at t
  exact ⟨cap_ge_one,enlarge t⟩

theorem two_degree_floor (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : TwoDegrees p R (P*q)) (l : q ≤ 1) (d : ℕ) :
    rowFloor p R P d = orValue d P q := by
  rw [floor_rejected pl e]
  conv_rhs => rw [← (rejected pl e).av_const (orValue d P q)]
  apply Law.av_congr
  intro v hv
  change 0 < (p 1).p v * ((1-rowMass p R v)/(1-P)) at hv
  have pos := pos_of_mul_pos_left hv
    (div_nonneg (sub_nonneg.mpr (Law.mass_one _ _)) (sub_pos.mpr pl).le)
  rcases t v pos with g|g
  · simp [g] at hv
  · change orValue d P (min 1 (rowMass p R v/P)) = _
    rw [g,mul_div_cancel_left₀ _ hp.ne',min_eq_right l]
end FormalResearch.Discrete.Paths.Fan
