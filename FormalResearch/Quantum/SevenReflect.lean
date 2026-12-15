import FormalResearch.Quantum.SevenSpin

/-!
# Paired offset constraints with no hidden inverse

The constraints on a reflected profile use its own complementary
bias. The formula clears the strictly positive price, and even
at zero width it never divides by the width.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def reflect (X : Offset) (t v : ℝ) :=
  (spin X).add ((tip t v (ratio t v)).scaled (width t))

variable {t v : ℝ}

set_option maxHeartbeats 3200000 in
theorem Pair.reflect (p : Pair t v) (X : Offset) (i : ℝ) :
    (delta (((spread X t i).walsh).dilate (1/h t)) v).scaled (h t) = Seven.reflect X t v := by
  have a := (h_pos p.x0).ne'
  have b := p.ratio_eq
  have c := congrArg (fun z => z*v) b
  have e := p.eq
  simp only [h,width] at b c e
  simp only [delta,Spectrum.dilate,Offset.scaled,Seven.reflect,Offset.add,Offset.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals simp only [h,width,spin,tip,spread,Spectrum.walsh]
  all_goals linarith only [b,c,e]

theorem Tangent.scaled {X : Offset} {r : ℝ} (f : Tangent X t) (a : 0 ≤ r) :
    Tangent (X.scaled r) t := by
  obtain ⟨p,b,c,d,e,g,i⟩ := f
  refine ⟨⟨mul_nonneg a p.a,mul_nonneg a p.b,mul_nonneg a p.c,
      mul_nonneg a p.d,mul_nonneg a p.e,mul_nonneg a p.f,mul_nonneg a p.g⟩,?_,?_,?_,?_,?_,?_⟩
  · have u := mul_nonneg a b
    simp only [gramA,Offset.scaled] at u ⊢
    linarith only [u]
  · have u := mul_nonneg a c
    simp only [gramB,Offset.scaled] at u ⊢
    linarith only [u]
  · have u := mul_nonneg a d
    simp only [bend₀,Offset.scaled] at u ⊢
    linarith only [u]
  · have u := mul_nonneg a e
    simp only [bend₁,Offset.scaled] at u ⊢
    linarith only [u]
  · have u := mul_nonneg a g
    simp only [bend₂,Offset.scaled] at u ⊢
    linarith only [u]
  · have u := mul_nonneg a i
    simp only [bend₃,Offset.scaled] at u ⊢
    linarith only [u]

theorem Spectrum.Window.both {l : Spectrum} (u : l.Window t v) (p : Pair t v) :
    Tangent (Seven.reflect (delta l t) t v) v ∧
    16*|l.i| ≤ (Seven.reflect (delta l t) t v).f + (Seven.reflect (delta l t) t v).g := by
  have a := h_pos p.x0
  rw [← p.reflect _ l.i,delta_recover _ _ u.norm u.price]
  refine ⟨u.backward.1.scaled a.le,?_⟩
  have b := mul_le_mul_of_nonneg_left u.backward.2 a.le
  change Seven.h t * (2*|1 / Seven.h t * (8*l.i)|) ≤
    Seven.h t * ((delta (l.reverse t) v).f+(delta (l.reverse t) v).g) at b
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1 / Seven.h t),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)] at b
  rw [show Seven.h t * (2*(1 / Seven.h t * (8*|l.i|))) = 16*|l.i| by field_simp; ring] at b
  rw [mul_add] at b
  exact b


end FormalResearch.Quantum.Renyi.Lower.Seven
