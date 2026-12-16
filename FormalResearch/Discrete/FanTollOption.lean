import FormalResearch.Discrete.FanTollUpper

/-!
# A matching with a single special letter per side
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

variable [NeZero m]

/-- The exceptional atom is none. All ordinary atoms have equal weight. -/
def tollLaw (m : ℕ) [NeZero m] (x : ℝ) (n : 0 ≤ x) (l : x ≤ 1) :
    Law (Option (Fin m)) where
  p y := match y with
    | none => x
    | some _ => (1-x)/m
  nn y := by
    cases y
    · exact n
    exact div_nonneg (sub_nonneg.mpr l) (Nat.cast_nonneg _)
  total := by
    have i : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    rw [Fintype.sum_option]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

def tollMatch (m : ℕ) (z : Fin 2 → Option (Fin m)) : Prop :=
  match z 0 with
  | none => z 1 ≠ none
  | some j => z 1 = none ∨ z 1 = some j

theorem toll_av (n : 0 ≤ h) (l : h ≤ 1) (f : Option (Fin m) → ℝ) :
    (tollLaw m h n l).av f = h*f none+(1-h)/m * ∑ j, f (some j) := by
  rw [Law.av,Fintype.sum_option,mul_sum]
  rfl

theorem toll_column_high (n : 0 ≤ h) (l : h ≤ 1) (m : ℕ) [NeZero m] :
    brushCol (tollMatch m) (tollLaw m h n l) none = 1-h := by
  have i : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [brushCol,toll_av]
  simp [brushMark,tollMatch,sides]

theorem toll_column_low (n : 0 ≤ h) (l : h ≤ 1) (i : Fin m) :
    brushCol (tollMatch m) (tollLaw m h n l) (some i) = h+(1-h)/m := by
  rw [brushCol,toll_av]
  simp [brushMark,tollMatch,sides]

theorem toll_row (n : 0 ≤ β) (l : β ≤ 1) (i : Fin m) :
    brushRow (tollMatch m) (tollLaw m β n l) (some i) = β+(1-β)/m := by
  rw [brushRow,toll_av]
  simp [brushMark,tollMatch,sides]

theorem toll_density (m : ℕ) [NeZero m] (n : 0 ≤ h) (l : h ≤ 1)
    (p : 0 ≤ β) (q : β ≤ 1) :
    Paths.density (sides (tollLaw m h n l) (tollLaw m β p q)) (tollMatch m) =
      β*(1-h)+(1-β)*(h+(1-h)/m) := by
  have i : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← (brush_means _ _).2]
  change (tollLaw m β p q).av (brushCol (tollMatch m) (tollLaw m h n l)) = _
  rw [toll_av,toll_column_high]
  simp only [toll_column_low,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end FormalResearch.Discrete.Paths.Fan
