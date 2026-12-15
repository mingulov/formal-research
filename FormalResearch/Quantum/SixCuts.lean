import FormalResearch.Quantum.SixCubic

/-!
# A dimension-free outer relaxation for both pictures

Two 3 by 3 real Gram tests and three linear inequalities are
imposed on both the original and the normalized Walsh profile.
These are necessary constraints; representability is not assumed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


/-- The two universal quadratic forms are ordinary 3 by 3 PSD tests. -/
structure Spectrum.Body (l : Spectrum) : Prop where
  xz : 0 ≤ l.x-l.z
  y : 0 ≤ l.x-2*l.y+l.z
  left : 0 ≤ l.v+l.w-l.y-l.z
  even : ∀ a b c, 0 ≤ cubicGram l a b c
  odd : ∀ a b c, 0 ≤ reverseGram l a b c

theorem Spectrum.Body.gap {l : Spectrum} (u : l.Body) : 0 ≤ l.u-4*l.v+3*l.w := by
  have g := u.odd 0 1 (-2)
  unfold reverseGram at g
  linarith

/-- Only polynomial conditions when the positive price is cleared. -/
structure Spectrum.Window (l : Spectrum) (p : ℝ) : Prop where
  norm : l.h = 1
  cost : l.cost = p
  direct : l.Body
  reverse : (l.walsh.dilate (1/p)).Body

variable {p q r x y : ℝ}

theorem Side.body (s : Side A B p) : (portrait A B).Body :=
  ⟨sub_nonneg.mpr (spread_nn s.a s.b).2, s.cone.d, s.cone.e,
    cubic_nonneg s.a s.b,reverse_nonneg s.a s.b⟩

theorem Side.window (s : Side A B p) : (portrait A B).Window p :=
  ⟨s.norm,s.portrait_cost,s.body,s.normalized_walsh ▸ s.dual.body⟩

/-- An explicit finite list of supports for a simpler sufficient test. -/
structure Spectrum.Cuts (l : Spectrum) (x : ℝ) : Prop where
  g4 : 0 ≤ l.x-2*l.y+l.z
  g5 : 0 ≤ l.v+l.w-l.y-l.z
  g7 : 0 ≤ l.x-l.z
  g8 : 0 ≤ l.u-4*l.v+3*l.w
  a1 : 0 ≤ cubicGram l (-3*x) 1 1
  b1 : 0 ≤ reverseGram l (-1) x (-x)

theorem Spectrum.Body.cuts {l : Spectrum} (s : l.Body) (x : ℝ) : l.Cuts x :=
  ⟨s.y,s.left,s.xz,s.gap,s.even _ _ _,s.odd _ _ _⟩

/-- For fixed x,y these are two equations and twelve linear inequalities. -/
structure Spectrum.Poly (l : Spectrum) (x y : ℝ) : Prop where
  norm : l.h = 1
  cost : l.cost = Six.h x
  direct : l.Cuts x
  reverse : (l.walsh.dilate (1 / (Six.h x))).Cuts y

theorem Spectrum.Window.poly {l : Spectrum} (s : l.Window p) (e : Six.h x = p) (y : ℝ) :
    l.Poly x y := by
  subst p
  exact ⟨s.norm,s.cost,s.direct.cuts x,s.reverse.cuts y⟩

end FormalResearch.Quantum.Renyi.Lower.Six
