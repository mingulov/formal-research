import FormalResearch.Quantum.SixWedge

/-!
# Bilinear certificates for the straddling domain

A candidate need only specify one bilinear form. Two margins are
fixed by the two BSC reference profiles. The second form and the
scalar correction follow from the first without a division by any
profile coordinate.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


/-- Bilinear on the six offset coordinates. -/
structure LinearPair (V : Offset → Offset → ℝ) : Prop where
  left : ∀ X Y Z a b, V ((X.scaled a).add (Y.scaled b)) Z = a*V X Z+b*V Y Z
  right : ∀ X Y Z a b, V X ((Y.scaled a).add (Z.scaled b)) = a*V X Y+b*V X Z

def partner (V : Offset → Offset → ℝ) (m : ℝ) (X Y : Offset) :=
  -(score X (spin Y) + m*X.c*(spin Y).c + V (spin X) (spin Y))/32

structure Margins (V : Offset → Offset → ℝ) (t v k s : ℝ) : Prop extends LinearPair V where
  row : ∀ Y, V (cap t v) Y = tax Y t
  col : ∀ X, V X (cap k s) = tax X k - wedge t v k s*(spin X).c/4

variable {V : Offset → Offset → ℝ} {t v k s : ℝ}

theorem Margins.left_reflect (g : Margins V t v k s) (X Y : Offset) :
    V (reflect X t v) Y = V (spin X) Y + width t*tax Y t := by
  have e : (spin X).scaled 1 = spin X := by simp [Offset.scaled]
  have f := g.left (spin X) (cap t v) Y 1 (width t)
  rw [e,g.row,one_mul] at f
  exact f

theorem score_linear (X Y Z : Offset) (a b : ℝ) :
    score X ((Y.scaled a).add (Z.scaled b)) = a*score X Y+b*score X Z := by
  simp only [score,Offset.add,Offset.scaled]
  ring

theorem Margins.right_reflect (g : Margins V t v k s) (q : Pair k s) (X Y : Offset) :
    partner V (wedge t v k s) X (reflect Y s k) =
      width s*tax X s - score X Y - wedge t v k s*X.c*Y.c - V (spin X) Y := by
  rw [partner,q.flip.reflect_spin,score_linear,g.right,g.col,spin_twice]
  have b : score X (cap k s) + tax (spin X) k = ratio k s*tax X s := spin_tax X k s _
  have f := congrArg (fun z => width s*ratio s k*z) b
  have a := congrArg (fun z => width s*tax X s*z) q.ratio_flip
  have c : (cap k s).c = 8 := rfl
  simp only [Offset.add,Offset.scaled,c]
  linarith only [f,a]

theorem Margins.decompose (g : Margins V t v k s) (q : Pair k s) (X Y : Offset) :
    h (t*s)-(spread X t).inner (spread Y s) =
      partner V (wedge t v k s) X (reflect Y s k) +
      V (reflect X t v) Y + wedge t v k s*X.c*Y.c := by
  rw [spread_inner,g.left_reflect,g.right_reflect q]
  ring

def Crosses (V : Offset → Offset → ℝ) (t v k s : ℝ) : Prop :=
  Margins V t v k s ∧
  (∀ X Y, Tangent X t → Tangent Y k → 0 ≤ partner V (wedge t v k s) X Y) ∧
  (∀ X Y, Tangent X v → Tangent Y s → 0 ≤ V X Y)

theorem Joint.crosses {r : ℝ} (u : Joint A B N E r)
    (a : Side A B (h t)) (b : Side N E (h s)) (p : Pair t v) (q : Pair k s)
    (i : k ≤ t) (f : Crosses V t v k s) : r ≤ h (t*s) := by
  obtain ⟨j,l,n⟩ := f
  obtain ⟨x,x'⟩ := a.both p
  obtain ⟨y,y'⟩ := b.both q.flip
  rw [← sub_nonneg,← u.portrait_inner a b]
  have e := j.decompose q (delta (portrait A B) t) (delta (portrait N E) s)
  rw [delta_recover _ _ a.norm a.portrait_cost,delta_recover _ _ b.norm b.portrait_cost] at e
  rw [e]
  exact add_nonneg (add_nonneg (l _ _ x y') (n _ _ x' y))
    (mul_nonneg (mul_nonneg (p.wedge_nn q i) x.positive.c) y.positive.c)

end FormalResearch.Quantum.Renyi.Lower.Six
