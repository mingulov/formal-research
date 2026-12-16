import FormalResearch.Discrete.FanGaugeExact

/-!
# A matching with one light bridge per ordinary column
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}

/-- Earlier: none is the good bulk, some none is the deficient
bulk, and some (some i) is bridge i. Later: none is the residual
column, some none is the hub candidate, and some (some i) is its
ordinary counterpart i. -/
abbrev CuspLetter (m : ℕ) := Option (Option (Fin m))

def cuspLaw (m : ℕ) (x y z : ℝ) (f : 0 < x) (g : 0 < y)
    (h : 0 < z) (u : x+y+m*z=1) : Law (CuspLetter m) where
  p b := match b with
    | none => x
    | some none => y
    | some (some _) => z
  nn b := by
    rcases b with _|(_|_)
    · exact f.le
    · exact g.le
    exact h.le
  total := by
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [u]

def cuspRel (m : ℕ) (z : Fin 2 → CuspLetter m) : Prop :=
  match z 0 with
  | none => z 1 = none
  | some none => z 1 ≠ none
  | some (some i) => z 1 = none ∨ z 1 = some (some i)

variable {f : 0 < x} {g : 0 < y} {h' : 0 < z} {o : x+y+m*z=1}

theorem cusp_pos (w : CuspLetter m) : 0 < (cuspLaw m x y z f g h' o).p w := by
  rcases w with _|(_|_)
  · exact f
  · exact g
  exact h'

theorem cusp_av (F : CuspLetter m → ℝ) :
    (cuspLaw m x y z f g h' o).av F =
      x*F none + (y*F (some none) + z*∑ i, F (some (some i))) := by
  rw [Law.av,Fintype.sum_option,Fintype.sum_option,mul_sum]
  rfl

theorem cusp_residual :
    brushCol (cuspRel m) (cuspLaw m x y z f g h' o) none = x := by
  change (cuspLaw m x y z f g h' o).mass (fun a => a=none) = x
  rw [Law.mass_single]
  rfl

theorem cusp_hub :
    brushCol (cuspRel m) (cuspLaw m x y z f g h' o) (some none) = 1-x := by
  change (cuspLaw m x y z f g h' o).mass (fun a => a≠none) = _
  rw [mass_compl _ (fun a => a=none),Law.mass_single]
  rfl

theorem cusp_normal (i : Fin m) :
    brushCol (cuspRel m) (cuspLaw m x y z f g h' o) (some (some i)) = x+z := by
  exact (gauge_pair_mass (cuspLaw m x y z f g h' o) (show (none : CuspLetter m) ≠ some (some i) by simp)).symm

theorem cusp_density {a b : ℝ} {i : 0 < a} {j' : 0 < b} {v : a+b+m*b=1} :
    Paths.density (sides (cuspLaw m x y z f g h' o) (cuspLaw m a b b i j' j' v))
        (cuspRel m) = a*x + (b*(1-x)+b*(m*(x+z))) := by
  rw [← (brush_means _ _).2]
  simp only [sides,if_true,show (1:Fin 2) ≠ 0 by decide,if_false,cusp_av,
    cusp_hub,cusp_residual,cusp_normal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end FormalResearch.Discrete.Paths.Fan
