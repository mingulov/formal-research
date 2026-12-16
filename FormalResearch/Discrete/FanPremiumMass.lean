import FormalResearch.Discrete.FanPremium

/-!
# The parameter attached to a subset of earlier letters

Collapse a chosen subset to a universal row of total mass a.
The normalized residual degree is independent of the leaf count.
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


def remainingPoint (P a : ℝ) := (P-a)/(P*(1-a))

theorem remaining_spec (hp : 0 < P) (pl : P < 1) (an : 0 ≤ a) (al : a < P) :
    remainingPoint P a ∈ Set.Icc (0:ℝ) 1 ∧
    universalShare P (remainingPoint P a) = a ∧
    remainingPoint P a = 1 - ((1-P)/P)*a/(1-a) := by
  have n := sub_pos.mpr (al.trans pl)
  have f : remainingPoint P a ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr al.le) (mul_pos hp n).le,
      (div_le_one (mul_pos hp n)).mpr ?_⟩
    linarith only [mul_le_of_le_one_left an pl.le]
  have z : a + P*remainingPoint P a*(1-a) = P := by
    rw [remainingPoint]
    field_simp
    ring
  refine ⟨f,?_,?_⟩
  · have u := sub_pos.mpr ((mul_le_of_le_one_right hp.le f.2).trans_lt pl)
    exact (div_eq_iff u.ne').mpr (by linarith only [z])
  unfold remainingPoint
  field_simp
  ring

theorem remaining_zero (hp : 0 < P) : remainingPoint P 0 = 1 := by
  simp [remainingPoint,div_self hp.ne']

theorem remaining_cap (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (an : 0 ≤ a) (al : a < P) :
    P*orValue d P (remainingPoint P a) = min P (a + min (1-a) P * remainingPoint P a ^ d) := by
  obtain ⟨f,k,_⟩ := remaining_spec hp pl an al
  have n := pow_nonneg f.1 d
  rw [orValue,if_pos hd,mul_min_of_nonneg _ _ hp.le,mul_one,orCost]
  simp only [k,mul_add,mul_min_of_nonneg _ _ hp.le,mul_div_cancel₀ _ hp.ne',
    min_mul_of_nonneg _ _ n]
  rw [← mul_assoc P ((1-a)/P),mul_div_cancel₀ _ hp.ne',min_comm (P * _)]

def stepScale (d : ℕ) (P : ℝ) := min (d:ℝ) (P/(1-P))
def redrawRate (d : ℕ) (P c : ℝ) := stepScale d P * (c/P-1)

theorem redraw_rate (hp : 0 < P) (pl : P < 1) (cp : P ≤ c) (cl : c ≤ 1) (d : ℕ) :
    0 ≤ redrawRate d P c ∧ redrawRate d P c ≤ 1 ∧ redrawRate d P c * P ≤ d*(c-P) := by
  have f := sub_pos.mpr pl
  have r := sub_nonneg.mpr ((one_le_div hp).mpr cp)
  have z : (c/P-1)*P = c-P := by rw [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  have n : 0 ≤ stepScale d P := le_min (Nat.cast_nonneg _) (div_nonneg hp.le f.le)
  refine ⟨mul_nonneg n r,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) r).trans ?_
    rw [div_mul_eq_mul_div,div_le_one f,mul_comm,z]
    linarith
  rw [redrawRate,mul_assoc,z]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr cp)

theorem rate_cases (d : ℕ) (hp : 0 < P) (pl : P < 1) (x : ℝ) :
    stepScale d P*x = d*x ∨ x = (1-P)/P*(stepScale d P*x) := by
  unfold stepScale
  rw [min_def]
  split
  · exact Or.inl rfl
  · right
    have z := sub_pos.mpr pl
    field_simp
end FormalResearch.Discrete.Paths.Fan
