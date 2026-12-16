import FormalResearch.Discrete.FanGaugeJoint

/-!
# The exceptional heavy surplus forces a third positive atom
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

variable {f : V → ℝ} {v y' : V}

theorem gauge_third (size : Fintype.card V ≤ 3) (e : q.av f = 1/2)
    (l : 1 ≤ 3*q.p v) (d : δ = 1/2-f v) (o : 0 < δ)
    (h : y' ≠ v) (n : q.p y' < 1/4) (small : ∀ z, 1/2 < f z → q.p z < 1/4)
    (b : q.p v*δ ≤ 2*(q.p y'*(f y'-1/2)))
    (a : 3*(f y'-1/2) < 4*δ) :
    ∃ z, y' ≠ z ∧ 1/2 < f z ∧ 1/12 ≤ q.p z ∧ 1/8 ≤ q.p y' ∧
        1/4 ≤ q.p y'+q.p z ∧ δ ≤ f y'-1/2 := by
  have i := mul_le_mul_of_nonneg_right l o.le
  have t := mul_le_mul_of_nonneg_left a.le (q.nn y')
  have k : 1/8 ≤ q.p y' := by
    apply le_of_mul_le_mul_right _ o
    linarith only [t,i,b]
  have m : q.p v < 2/3 := by
    apply lt_of_mul_lt_mul_right _ o.le
    linarith only [b,t,mul_lt_mul_of_pos_right n o]
  have j : q.p y'*(f y'-1/2)<q.p v*δ := by
    linarith only [t,i,mul_lt_mul_of_pos_right n o]
  have g : 0 < ∑ z ∈ (univ.erase v).erase y', q.p z*(f z-1/2) := by
    have w : ∑ z, q.p z*(f z-1/2) = 0 := by
      change q.av (fun y => f y-1/2) = 0
      rw [Law.av_sub,Law.av_const,e,sub_self]
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨h,mem_univ _⟩),
      sum_erase_eq_sub (mem_univ v),w]
    rw [d] at j
    linarith only [j]
  obtain ⟨z,hz,u⟩ : ∃ z ∈ (univ.erase v).erase y', 0 < q.p z*(f z-1/2) := by
    by_contra! w
    exact g.not_ge (sum_nonpos w)
  obtain ⟨t,r⟩ := mem_erase.mp hz
  have y := (mem_erase.mp r).1
  have v' := sub_pos.mp (pos_of_mul_pos_right u (q.nn z))
  have p : (univ : Finset V) = {z,y',v} := by
    symm
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    simp [t,h,y,size]
  have r' := q.total
  rw [p] at r'
  simp [t,h,y] at r'
  have qz := small z v'
  have w : 1/2 ≤ q.p v := by linarith only [qz,n,r']
  have f' : 0 < f y'-1/2 := by
    exact pos_of_mul_pos_right (pos_of_mul_pos_right
      ((mul_pos (by linarith only [l] : 0 < q.p v) o).trans_le b) (by norm_num)) (q.nn y')
  exact ⟨z,t.symm,v',by linarith only [m,r',n],k,by linarith only [m,r'],
    by linarith only [b,mul_le_mul_of_nonneg_right w o.le,mul_lt_mul_of_pos_right n f']⟩

end FormalResearch.Discrete.Paths.Fan
