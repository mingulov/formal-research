import FormalResearch.Quantum.LowerAxes

/-!
# Classification of the equality profiles

The two support axes cannot mix at positive width. On the
noncommutative axis equality forces the two entropies to sum
to the threshold. Endpoints are dealt with separately.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {x y z t d e f g : ℝ}

theorem saturation {a b L T : ℝ} (an : 0 ≤ a) (al : a ≤ L) (bt : b ≤ T)
    (lp : 0 < L) (tp : 0 < T) (eq : a*b = L*T) : a = L ∧ b = T := by
  have ha := mul_le_mul_of_nonneg_left bt an
  have k := le_antisymm al (le_of_mul_le_mul_right (eq ▸ ha) tp)
  rw [k] at eq
  exact ⟨k,mul_left_cancel₀ lp.ne' eq⟩

theorem Pair.nomix (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (l : 0 < width x) (m : 0 < width z)
    (j : rawGap d e f g = 6*width x*width z) (a : d = 0) (b : g = 0) : False := by
  have k := mul_le_mul_of_nonneg_right (s.maximal u).1 v.dn
  have h := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (r.maximal v).2 ((mul_lt_mul_of_pos_right (r.small m) m).trans_eq
      (one_mul _))) l
  unfold rawGap at j
  rw [a,b] at j
  linarith

theorem Pair.far (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (p : 8 ≤ h x * h z) (l : 0 < width x) (m : 0 < width z)
    (j : rawGap d e f g = 6*width x*width z) (a : e = 0) (b : g = 0) :
    h x*h z = 8 ∧ 4*d = h x*width y ∧ 4*f = h z*width t := by
  have yz : y ≤ z := by
    rw [← h_compare s.y0 r.x0,s.dual,div_le_iff₀ (h_pos s.x0),mul_comm]
    exact p
  have lz := (mul_le_mul_of_nonneg_right (s.flip.ratio_anti r yz) m.le)
  have he : 2*d/3*(2*f/3) = ratio x y*width x*(ratio y x*width z) := by
    unfold rawGap at j
    rw [a,b] at j
    have e := s.product
    unfold dualGap at e
    linarith [congrArg (fun q : ℝ => q*width x*width z) e]
  obtain ⟨i,k⟩ := saturation (by linarith [u.dn] : 0 ≤ 2*d/3)
    (s.maximal u).2 ((r.maximal v).2.trans lz)
    (mul_pos s.ratio_pos l) (mul_pos s.flip.ratio_pos m) he
  have eq := le_antisymm lz (k ▸ (r.maximal v).2)
  have hzy : y = z := by
    rcases yz.eq_or_lt with q|q
    · exact q
    · exact False.elim ((mul_lt_mul_of_pos_right (s.flip.ratio_strict r q) m).ne eq)
  exact ⟨by rw [← hzy,s.eq],by linarith [s.width_eq],by linarith [r.width_eq]⟩

def Equality (x y z t d e f g : ℝ) :=
  width x = 0 ∨ width z = 0 ∨
    (d = 0 ∧ e = width x ∧ f = 0 ∧ g = width z) ∨
    (h x*h z = 8 ∧ e = 0 ∧ 4*d = h x*width y ∧ g = 0 ∧ 4*f = h z*width t)

theorem Pair.characterize (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (p : 8 ≤ h x * h z) :
    rawGap d e f g = 6*width x*width z ↔ Equality x y z t d e f g := by
  constructor
  · intro j
    rcases s.width_nn.eq_or_lt with k|l
    · exact Or.inl k.symm
    rcases r.width_nn.eq_or_lt with k|m
    · exact Or.inr (Or.inl k.symm)
    have h : rawGap f g d e = 6*width z*width x := by unfold rawGap at *; linarith
    have a := s.axis r u v p l m j
    have b := r.axis s v u (by rw [mul_comm]; exact p) m l h
    right; right
    rcases a with a|a <;> rcases b with b|b
    · unfold rawGap at j
      rw [a,b] at j
      obtain ⟨i,k⟩ := saturation u.en (s.maximal u).1 (r.maximal v).1 l m (by linarith)
      exact Or.inl ⟨a,i,b,k⟩
    · exact False.elim (s.nomix r u v l m j a b)
    · exact False.elim (r.nomix s v u m l h b a)
    · obtain ⟨i,k,n⟩ := s.far r u v p l m j a b
      exact Or.inr ⟨i,a,k,b,n⟩
  · rintro (a|a|⟨a,b,c,i⟩|⟨a,b,c,i,k⟩)
    · simp [rawGap,a,(s.null u a).1,(s.null u a).2]
    · simp [rawGap,a,(r.null v a).1,(r.null v a).2]
    · rw [rawGap,a,b,c,i]
      ring
    · have hzy : z = y := by
        have h₁ := mul_left_cancel₀ (h_pos s.x0).ne' (a.trans s.eq.symm)
        exact le_antisymm ((h_compare r.x0 s.y0).mp h₁.le) ((h_compare s.y0 r.x0).mp h₁.ge)
      have htx : t = x := by
        have h₁ := mul_left_cancel₀ (h_pos r.x0).ne'
          (r.eq.trans (show h z*h x = 8 by rwa [mul_comm]).symm)
        exact le_antisymm ((h_compare r.y0 s.x0).mp h₁.le) ((h_compare s.x0 r.y0).mp h₁.ge)
      rw [← hzy] at c
      rw [htx] at k
      rw [rawGap,b,i]
      have m := congrArg₂ (· * ·) c k
      linarith [congrArg (fun q : ℝ => q*width x*width z) a]

end FormalResearch.Quantum.Renyi.Lower
