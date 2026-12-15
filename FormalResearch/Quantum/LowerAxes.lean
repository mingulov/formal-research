import FormalResearch.Quantum.LowerHGT

/-!
# Equality for the two support lines

The minorant slope loses strictly whenever the bias is nonzero.
The paired lines therefore both have room to spare off the axes.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {x y z t d e f g : ℝ}

theorem Pair.small (s : Pair x y) (l : 0 < width x) : ratio x y < 1 := by
  have a : Pair 0 1 := by constructor <;> norm_num [h]
  have v : 0 < x := by
    rcases s.x0.eq_or_lt with q|q
    · simp [width,← q] at l
    · exact q
  have r := a.ratio_strict s v
  norm_num [ratio,h,fac] at r ⊢
  linarith

theorem Pair.width_nn (s : Pair x y) : 0 ≤ width x :=
  mul_nonneg s.x0 (sub_nonneg.mpr s.x1)

theorem Pair.flip_pos (s : Pair x y) (l : 0 < width x) : 0 < width y := by
  have t := s.width_eq
  exact pos_of_mul_pos_right (t.symm ▸ mul_pos (mul_pos (by norm_num) s.ratio_pos) l)
    (h_pos s.x0).le

theorem Pair.support_strict (s : Pair x y) (u : Feasible (h x) d e)
    (l : 0 < width x) (q : 0 < d) :
    e+slope (ratio y x)*(2*d/3) < width x := by
  have v : 0 < x := by
    rcases s.x0.eq_or_lt with k|k
    · simp [width,← k] at l
    · exact k
  have z : slope (ratio y x) < 3/2*coeff x :=
    lt_of_le_of_lt (shape_incr s.cap_bound (cap_five s.x0 s.x1)) (cap_minorant_strict v)
  linarith [mul_lt_mul_of_pos_right z q,point.tangent s.x0 s.x1 u.dn u.normal]

theorem Pair.shrink (s : Pair x y) (u : Feasible (h x) d e) (l : 0 < width x)
    (q : 0 < d) (r : 0 < e) :
    ∃ L < width x, Sector (ratio x y) (ratio y x) (2*d/3) e L := by
  have a := s.support_strict u l q
  have t := u.dual
  rw [← s.dual] at t
  have hp := h_pos s.x0
  have v := s.flip.support_strict t (s.flip_pos l) (by positivity)
  field_simp at v
  have k : (2*d/3+dualGap*slope (ratio x y)*e)/ratio x y < width x := by
    rw [div_lt_iff₀ s.ratio_pos]
    unfold dualGap
    linarith [s.width_eq]
  refine ⟨_,max_lt a k,by linarith,u.en,le_max_left _ _,?_⟩
  rw [mul_comm (ratio x y),← div_le_iff₀ s.ratio_pos]
  exact le_max_right _ _

theorem Pair.axis (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (p : 8 ≤ h x * h z) (l : 0 < width x) (m : 0 < width z)
    (j : rawGap d e f g = 6*width x*width z) : d = 0 ∨ e = 0 := by
  by_contra! a
  obtain ⟨L,hL,hS⟩ := s.shrink u l (lt_of_le_of_ne u.dn (Ne.symm a.1))
    (lt_of_le_of_ne u.en (Ne.symm a.2))
  have yz : y ≤ z := by
    rw [← h_compare s.y0 r.x0,s.dual,div_le_iff₀ (h_pos s.x0),mul_comm]
    exact p
  have tx := s.flip.antitone r yz
  have w := (r.sector v).widen r.ratios (s.flip.ratio_anti r yz) (r.flip.ratio_anti s tx)
  have k := Sector.product s.ratios hS w
  unfold rawGap at j
  linarith [mul_lt_mul_of_pos_right hL m]

theorem Pair.maximal (s : Pair x y) (u : Feasible (h x) d e) :
    e ≤ width x ∧ 2*d/3 ≤ ratio x y * width x := by
  have t := s.sector u
  have a := s.ratios
  have b := (zero_le_one.trans (slope_low a.bl a.bh))
  have c := (zero_le_one.trans (slope_low a.al a.ah))
  exact ⟨by linarith [t.first,mul_nonneg b t.xn],
    by linarith [t.second,mul_nonneg (mul_nonneg (by norm_num [dualGap] : 0 ≤ dualGap) c) t.yn]⟩

theorem Pair.null (s : Pair x y) (u : Feasible (h x) d e) (k : width x = 0) :
    d = 0 ∧ e = 0 := by
  obtain ⟨a,b⟩ := s.maximal u
  rw [k,mul_zero] at b
  exact ⟨by linarith [u.dn],by linarith [u.en]⟩

end FormalResearch.Quantum.Renyi.Lower
