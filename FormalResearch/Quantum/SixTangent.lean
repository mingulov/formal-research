import FormalResearch.Quantum.SixSpin

/-!
# Paired offset constraints with no hidden inverse

The constraints on a reflected profile use its own complementary
bias. The formula clears the strictly positive price, and even
at zero width it never divides by the width.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def reflect (X : Offset) (t v : ℝ) :=
  (spin X).add ((tip t v (ratio t v)).scaled (width t))

variable {t v : ℝ}

set_option maxHeartbeats 2400000 in
theorem Pair.reflect (p : Pair t v) (X : Offset) :
    (delta (((spread X t).walsh).dilate (1/h t)) v).scaled (h t) = Six.reflect X t v := by
  have a := (h_pos p.x0).ne'
  have b := p.ratio_eq
  have c := congrArg (fun z => z*v) b
  have e := p.eq
  simp only [h,width] at b c e
  simp only [delta,Spectrum.dilate,Offset.scaled,Six.reflect,Offset.add,Offset.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals simp only [h,width,spin,tip,spread,Spectrum.walsh]
  all_goals linarith only [b,c,e]

theorem Side.reflect (s : Side A B (h t)) (p : Pair t v) :
    (delta (portrait (dualA A B (h t)) (dualB A B (h t))) v).scaled (h t) =
      Six.reflect (delta (portrait A B) t) t v := by
  rw [s.normalized_walsh,← p.reflect,delta_recover _ _ s.norm s.portrait_cost]

def bend₀ (X : Offset) (t : ℝ) :=
  (60*t+30)*X.a-2*X.b-30*t*X.c-6*t*X.d+3*X.f

def bend₁ (X : Offset) (t : ℝ) :=
  (180*t+90)*X.a-6*X.b-45*t*X.c-3*t*X.d-15*X.e-X.f

def bend₂ (X : Offset) (t : ℝ) :=
  (60*t+30)*X.a-2*X.b-75*t*X.c-21*t*X.d+15*X.e+33*X.f

structure Tangent (X : Offset) (t : ℝ) : Prop where
  positive : X.Positive
  right : 0 ≤ sGap X
  zero : 0 ≤ bend₀ X t
  plus : 0 ≤ bend₁ X t
  minus : 0 ≤ bend₂ X t

theorem Side.tangent (s : Side A B (h t)) (a : 0 ≤ t) :
    Tangent (delta (portrait A B) t) t := by
  have n := s.sector a
  let X := delta (portrait A B) t
  have f : ∀ b c, 0 ≤ cubicGram (spread X t) b 1 c := by
    intro b c
    rw [show spread X t = portrait A B from delta_recover _ _ s.norm s.portrait_cost]
    exact s.body.even _ _ _
  refine ⟨n.positive,n.right,?_,?_,?_⟩
  · have g := f (-2*t) 0
    simp only [cubicGram,spread] at g
    change 0 ≤ bend₀ X t
    unfold bend₀
    linarith only [g]
  · have g := f (-3*t) 1
    simp only [cubicGram,spread] at g
    change 0 ≤ bend₁ X t
    unfold bend₁
    linarith only [g]
  · have g := f (-t) (-1)
    simp only [cubicGram,spread] at g
    change 0 ≤ bend₂ X t
    unfold bend₂
    linarith only [g]

theorem Tangent.scaled {X : Offset} {r : ℝ} (f : Tangent X t) (a : 0 ≤ r) :
    Tangent (X.scaled r) t := by
  obtain ⟨p,b,c,d,e⟩ := f
  refine ⟨⟨mul_nonneg a p.a,mul_nonneg a p.b,mul_nonneg a p.c,
      mul_nonneg a p.d,mul_nonneg a p.e,mul_nonneg a p.f⟩,?_,?_,?_,?_⟩
  · have g := mul_nonneg a b
    simp only [sGap,Offset.scaled] at g ⊢
    linarith
  · have g := mul_nonneg a c
    simp only [bend₀,Offset.scaled] at g ⊢
    linarith
  · have g := mul_nonneg a d
    simp only [bend₁,Offset.scaled] at g ⊢
    linarith
  · have g := mul_nonneg a e
    simp only [bend₂,Offset.scaled] at g ⊢
    linarith

theorem Side.both (s : Side A B (h t)) (p : Pair t v) :
    Tangent (delta (portrait A B) t) t ∧
    Tangent (Six.reflect (delta (portrait A B) t) t v) v := by
  have g : Side (dualA A B (h t)) (dualB A B (h t)) (h v) := by
    rw [p.dual]; exact s.dual
  rw [← s.reflect p]
  exact ⟨s.tangent p.x0,(g.tangent p.y0).scaled s.pos.le⟩

end FormalResearch.Quantum.Renyi.Lower.Six
