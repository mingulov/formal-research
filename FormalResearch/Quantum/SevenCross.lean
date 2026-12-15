import FormalResearch.Quantum.SevenWedge

/-!
# Bilinear certificates for the entire order-seven triangle

A candidate need only specify one bilinear form. Two margins are
fixed by the two BSC reference profiles. The second form and the
scalar correction follow from the first without a division by any
profile coordinate.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


/-- Bilinear on the seven offset coordinates. -/
structure LinearPair (V : Offset → Offset → ℝ) : Prop where
  left : ∀ X Y Z a b, V ((X.scaled a).add (Y.scaled b)) Z = a*V X Z+b*V Y Z
  right : ∀ X Y Z a b, V X ((Y.scaled a).add (Z.scaled b)) = a*V X Y+b*V X Z

def partner (V : Offset → Offset → ℝ) (m : ℝ) (X Y : Offset) :=
  -(score X (spin Y) + m*X.c*(spin Y).c + V (spin X) (spin Y))/64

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
  have c : (cap k s).c = 16 := rfl
  simp only [Offset.add,Offset.scaled,c]
  linarith only [f,a]

theorem Margins.decompose (g : Margins V t v k s) (q : Pair k s) (X Y : Offset) (i j : ℝ) :
    h (t*s)-(spread X t i).inner (spread Y s j) =
      partner V (wedge t v k s) X (reflect Y s k) +
      V (reflect X t v) Y + wedge t v k s*X.c*Y.c + 14*i*j := by
  rw [spread_inner,g.left_reflect,g.right_reflect q]
  ring

def pay (X Y : Offset) := 7/32*(X.f+X.g)*(Y.f+Y.g)

structure Crosses (V : Offset → Offset → ℝ) (t v k s : ℝ) : Prop extends Margins V t v k s where
  left_pay : ∀ X Y, Tangent X t → Tangent Y k → pay X Y ≤ partner V (wedge t v k s) X Y
  right_pay : ∀ X Y, Tangent X v → Tangent Y s → pay X Y ≤ V X Y

theorem Crosses.pays {l r : Spectrum} (f : Crosses V t v k s)
    (p : Pair t v) (q : Pair k s) (a : l.Window t v) (b : r.Window s k) :
    0 ≤ partner V (wedge t v k s) (delta l t) (reflect (delta r s) s k) + 7*l.i*r.i ∧
    0 ≤ V (reflect (delta l t) t v) (delta r s) + 7*l.i*r.i := by
  obtain ⟨x,g⟩ := a.both p
  obtain ⟨y,d⟩ := b.both q.flip
  have j := neg_le_abs (l.i*r.i)
  rw [abs_mul] at j
  constructor
  · have m := f.left_pay _ _ a.forward.1 y
    have e := mul_le_mul a.forward.2 d (by positivity)
      (add_nonneg a.forward.1.positive.f a.forward.1.positive.g)
    unfold pay at m
    linarith only [e,m,j]
  · have m := f.right_pay _ _ x b.forward.1
    have e := mul_le_mul g b.forward.2 (by positivity)
      (add_nonneg x.positive.f x.positive.g)
    unfold pay at m
    linarith only [e,m,j]

theorem Crosses.price {l r : Spectrum} (f : Crosses V t v k s)
    (p : Pair t v) (q : Pair k s) (i : k ≤ t)
    (a : l.Window t v) (b : r.Window s k) : l.inner r ≤ h (t*s) := by
  obtain ⟨g,d⟩ := f.pays p q a b
  have e := f.decompose q (delta l t) (delta r s) l.i r.i
  rw [delta_recover _ _ a.norm a.price,delta_recover _ _ b.norm b.price] at e
  have n := mul_nonneg (mul_nonneg (p.wedge_nn q i) a.forward.1.positive.c) b.forward.1.positive.c
  linarith only [g,d,e,n]


end FormalResearch.Quantum.Renyi.Lower.Seven
