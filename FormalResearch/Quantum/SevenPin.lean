import FormalResearch.Quantum.SevenCross

/-!
# A free bilinear form with prescribed margins

The c-coordinate of each cap is exactly sixteen. Eliminate one
row and one column, leaving 36 free matrix coefficients.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def shift (X : Offset) (t v : ℝ) :=
  X.add ((cap t v).scaled (-X.c/16))

def pin (V : Offset → Offset → ℝ) (t v k s : ℝ) (X Y : Offset) :=
  V (shift X t v) (shift Y k s) + X.c/16*tax Y t +
    Y.c/16*(tax (shift X t v) k - wedge t v k s*(spin (shift X t v)).c/4)

variable {V : Offset → Offset → ℝ} {t v k s : ℝ}

theorem shift_lin (X Y : Offset) (t v a b : ℝ) :
    shift ((X.scaled a).add (Y.scaled b)) t v =
    ((shift X t v).scaled a).add ((shift Y t v).scaled b) := by
  simp only [shift,Offset.add,Offset.scaled,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem shift_cap (t v : ℝ) :
    shift (cap t v) t v = ((cap t v).scaled 0).add ((cap t v).scaled 0) := by
  have g : (cap t v).c = 16 := rfl
  simp only [shift,Offset.add,Offset.scaled,g,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem LinearPair.pin (u : LinearPair V) (t v k s : ℝ) :
    LinearPair (Seven.pin V t v k s) := by
  constructor
  · intro X Y Z a b
    rw [Seven.pin,shift_lin,u.left,spin_add,spin_scaled,spin_scaled]
    simp only [Seven.pin,tax,Offset.add,Offset.scaled]
    ring
  · intro X Y Z a b
    rw [Seven.pin,shift_lin,u.right]
    simp only [Seven.pin,tax,Offset.add,Offset.scaled]
    ring

theorem LinearPair.margins (u : LinearPair V) (p : Pair t v) (k s : ℝ) :
    Margins (Seven.pin V t v k s) t v k s := by
  refine ⟨u.pin t v k s,?_,?_⟩
  · intro Y
    have g : (cap t v).c = 16 := rfl
    rw [Seven.pin,shift_cap,u.left,g,spin_add,spin_scaled]
    simp only [tax,Offset.scaled,Offset.add]
    ring
  · intro X
    have g : (cap k s).c = 16 := rfl
    have d : (spin (cap t v)).c = -ratio t v * 16 := by
      rw [cap,spin_tip _ _ p.ratio_flip]
      rfl
    rw [Seven.pin,shift_cap,u.right,g,shift,spin_add,spin_scaled]
    have b := congrArg (fun z => X.c*z) (p.wedge_balance k s)
    simp only [tax,Offset.scaled,Offset.add,d] at b ⊢
    linarith only [b]
theorem triangle_of_crosses
    (z : ∀ t v k s, Pair t v → Pair k s → 3/13 ≤ t → k ≤ t → t < 1 →
      ∃ V, Crosses V t v k s) : Triangle := by
  intro t v k s p q a b c l r f g
  obtain ⟨V,u⟩ := z t v k s p q a b c
  exact u.price p q b f g


end FormalResearch.Quantum.Renyi.Lower.Seven
