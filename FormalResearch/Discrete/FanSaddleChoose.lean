import FormalResearch.Discrete.FanSaddleBright

/-!
# Reprice at the largest ordinary label
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_choose (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y) :
    ∃ w, w ≠ y ∧ w ≠ z ∧ 1 ≤ q.p y + q.p z + ((M:ℝ)-2)*q.p w := by
  let B := univ.filter (fun i => i ≠ y ∧ i ≠ z)
  obtain ⟨t,f,o,_⟩ := saddle_colder r e z
  obtain ⟨w,i,a⟩ := exists_max_image B q.p ⟨t,mem_filter.mpr ⟨mem_univ _,f,o⟩⟩
  obtain ⟨n,k⟩ := (mem_filter.mp i).2
  refine ⟨w,n,k,?_⟩
  have g (i : V) (h : i ∈ (univ : Finset V)) :
      q.p i ≤ q.p w + (q.p y-q.p w)*(if i=y then 1 else 0) +
        (q.p z-q.p w)*(if i=z then 1 else 0) := by
    by_cases j : i=y
    · subst i
      rw [if_pos rfl,if_neg d.symm]
      linarith
    rw [if_neg j]
    by_cases k : i=z
    · subst i
      rw [if_pos rfl]
      linarith
    rw [if_neg k]
    linarith only [a i (mem_filter.mpr ⟨h,j,k⟩)]
  have l := sum_le_sum g
  rw [q.total,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at l
  simp only [sum_ite_eq',mem_univ,if_true] at l
  have p : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast r.size
  linarith only [l,mul_le_mul_of_nonneg_right p (q.nn w)]

theorem saddle_reprice (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (d : z ≠ y)
    (b : saddleMissing R v y z α τ)
    (n : 1 ≤ q.p y + q.p z + ((M:ℝ)-2)*q.p w)
    (l : g=2*P+((M:ℝ)-2)*q.p w-1) :
    P < q.p w ∧ q.p w ≤ u ∧ 0 < g ∧ ε*τ/2 ≤ g*(brushCol R v y-1/2) := by
  have t : q.p y-q.p z ≤ g := by linarith only [l,n,saddle_peak r e]
  have h := (saddle_gain r e d b).trans (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr e))
  have p : 0 < g := pos_of_mul_pos_left
    ((by exact div_pos (mul_pos r.pos r.gap) (by norm_num) :
      0 < ε*τ/2).trans_le h) (sub_nonneg.mpr e)
  refine ⟨?_,(saddle_under r w).le.trans r.hi,p,h⟩
  have c : (5:ℝ) ≤ M := by exact_mod_cast r.many
  have a := mul_le_mul_of_nonneg_right (show 1 ≤ (M:ℝ)-2 by linarith only [c]) r.pos.le
  by_contra! i
  linarith only [r.bound,p,l,a,r.pos,mul_le_mul_of_nonneg_left i (by linarith only [c] : 0 ≤ (M:ℝ)-2),
    mul_le_mul_of_nonneg_left r.mid (by linarith only [c] : 0 ≤ (M:ℝ)-2)]

end FormalResearch.Discrete.Paths.Fan
