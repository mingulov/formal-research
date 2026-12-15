import FormalResearch.Quantum.SixTangent

/-!
# The remaining scalar branch correction

The two entropy candidates coincide on the seam. The correction
is strictly positive on the other side, including where one of
the two complementary widths vanishes.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def cap (t v : ℝ) := tip t v (ratio t v)

def wedge (t v k s : ℝ) :=
  (tax (cap k s) t - tax (cap t v) k)/(2*ratio t v)

variable {t v k s : ℝ}

theorem Pair.ratio_anti (p : Pair t v) (q : Pair k s) (a : k ≤ t) :
    ratio t v ≤ ratio k s := by
  rw [ratio,ratio,div_le_div_iff₀ (mul_pos (h_pos p.x0) (fac_pos p.y0))
    (mul_pos (h_pos q.x0) (fac_pos q.y0))]
  linarith only [q.ratio_bound p a]

theorem wedge_numerator (t v k s : ℝ) :
    tax (cap k s) t - tax (cap t v) k =
      15/31*(ratio k s*kernel t s-ratio t v*kernel k v) := by
  simp only [cap,tip,kernel,tax]
  ring

theorem Pair.wedge_pos (p : Pair t v) (q : Pair k s) (a : k < t) :
    0 < wedge t v k s := by
  rw [wedge,wedge_numerator]
  have v₀ := p.y0
  have t₀ := p.x0
  have k₀ := q.x0
  have s₀ := q.y0
  have g : kernel k v < kernel t s := by
    have d := q.antitone p a.le
    unfold kernel
    linarith only [d,a,mul_le_mul a.le d v₀ t₀]
  have f : ratio t v*kernel k v < ratio k s*kernel t s :=
    (mul_lt_mul_of_pos_left g p.ratio_pos).trans_le
      (mul_le_mul_of_nonneg_right (p.ratio_anti q a.le) (by unfold kernel; positivity))
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr f)) (mul_pos (by norm_num) p.ratio_pos)

theorem Pair.wedge_nn (p : Pair t v) (q : Pair k s) (a : k ≤ t) :
    0 ≤ wedge t v k s := by
  rcases a.eq_or_lt with rfl|b
  · have f := le_antisymm (p.antitone q le_rfl) (q.antitone p le_rfl)
    rw [wedge,f,sub_self,zero_div]
  · exact (p.wedge_pos q b).le

theorem Pair.wedge_balance (p : Pair t v) (k s : ℝ) :
    2*ratio t v*wedge t v k s = tax (cap k s) t-tax (cap t v) k := by
  rw [wedge,mul_div_cancel₀ _ (mul_pos (by norm_num) p.ratio_pos).ne']

theorem Pair.reflect_spin (p : Pair t v) (X : Offset) :
    spin (Six.reflect X t v) = (X.scaled 32).add ((cap v t).scaled (-(width t*ratio t v))) := by
  rw [Six.reflect,spin_add,spin_twice,spin_scaled,spin_tip _ _ p.ratio_flip]
  simp only [cap,Offset.scaled,Offset.mk.injEq,Offset.add]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

end FormalResearch.Quantum.Renyi.Lower.Six
