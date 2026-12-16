import FormalResearch.Discrete.FanOrMinimum

/-!
# One rejection-biased bound for every number of leaves

A low row is charged in proportion to its rejection probability.
This weighting depends on the input, but not the star degree.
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


def orValue (d : ℕ) (P q : ℝ) :=
  if 2 ≤ d then min 1 (orCost d P q) else 1

def rejectScore (d : ℕ) (P b : ℝ) := (1-b)/(1-P) * orValue d P (min 1 (b/P))

theorem orValue_pos (d : ℕ) (hp : 0 < P) (pl : P < 1) (n : 0 ≤ q) (l : q ≤ 1) :
    0 < orValue d P q := by
  unfold orValue
  split
  · rename_i h
    exact lt_min zero_lt_one ((inverse_bounds le_rfl h hp pl).1.trans_le
      ((test_star h hp pl).2 q ⟨n,l⟩))
  · exact zero_lt_one

theorem orValue_le (d : ℕ) (P q : ℝ) : orValue d P q ≤ 1 := by
  unfold orValue
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem orValue_end (d : ℕ) (hp : 0 < P) (pl : P < 1) : orValue d P 1 = 1 := by
  have a : universalShare P 1 = 0 := by simp [universalShare]
  have y : 1 ≤ P⁻¹ := by simpa using (one_le_div hp).mpr pl.le
  simp [orValue,orCost,a,y]

theorem rejectScore_above (d : ℕ) (hp : 0 < P) (pl : P < 1) (cp : P ≤ c) :
    rejectScore d P c = (1-c)/(1-P) := by
  rw [rejectScore,min_eq_left ((one_le_div hp).mpr cp),orValue_end d hp pl,mul_one]

theorem rejectScore_flat (d : ℕ) (hp : 0 < P) (pl : P < 1) : rejectScore d P P = 1 := by
  rw [rejectScore_above d hp pl le_rfl,div_self (sub_pos.mpr pl).ne']

theorem orValue_cont (d : ℕ) (hp : 0 < P) (pl : P < 1) :
    ContinuousOn (orValue d P) (Set.Icc 0 1) := by
  unfold orValue
  by_cases z : 2 ≤ d
  · simp only [z,ite_true]
    exact continuousOn_const.inf (orCost_cont d hp pl)
  · simp only [z,ite_false]
    exact continuousOn_const
end FormalResearch.Discrete.Paths.Fan
