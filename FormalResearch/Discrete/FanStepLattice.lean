import FormalResearch.Discrete.FanStepWindow

/-!
# Keep the relative size of a low-row deficit

A drop from Q to q discounts the d-th power. The same drop controls
how far below one the density can lie, because p−b is on the 1/n² mesh.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x q P : ℝ} {d : ℕ}

def stepDefect (x q : ℝ) := (1-q)*(x*(x-1)+1)-1

theorem step_defect_id (v : 2 ≤ x) (q : ℝ) :
    1-q = (1+stepDefect x q)*(1-widthQ x) := by
  have n : 0 < x := by linarith
  have a : 0 < x-1 := by linarith
  unfold stepDefect widthQ
  field_simp
  ring

theorem step_defect_nn (v : 2 ≤ x) (t : q ≤ widthQ x) : 0 ≤ stepDefect x q := by
  have m := sub_pos.mpr (width_range (by linarith : 1 ≤ x)).2.1
  apply le_of_mul_le_mul_right _ m
  linarith only [step_defect_id v q,t]

theorem step_defect_power (v : 2 ≤ x) (nn : 0 ≤ q) (t : q ≤ widthQ x) (d : ℕ) :
    q^d * (1+(d:ℝ)/x^2 * stepDefect x q) ≤ widthQ x^d := by
  have n : 0 < x := by linarith
  have l := t.trans (width_range (by linarith : 1 ≤ x)).2.1.le
  have f := step_defect_nn v t
  have b : q * (1+stepDefect x q/x^2) ≤ widthQ x := by
    have z : q * stepDefect x q ≤ x^2 * (widthQ x-q) := by
      refine (mul_le_of_le_one_left f l).trans ?_
      unfold stepDefect
      have g : (x*(x-1)+1)*widthQ x = x*(x-1) := by
        have a : 0 < x-1 := by linarith
        unfold widthQ
        field_simp
      linarith only [g,mul_nonneg (show 0 ≤ x-1 by linarith) (sub_nonneg.mpr t)]
    field_simp
    linarith only [z]
  have u := one_add_mul_le_pow (show (-2:ℝ) ≤ stepDefect x q/x^2 by
    exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) d
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at u
  refine (mul_le_mul_of_nonneg_left u (pow_nonneg nn d)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg nn (by positivity)) b _

theorem step_second_defect (v : 2 ≤ x) (t : q ≤ secondQ x) : 1/x ≤ stepDefect x q := by
  have n : 0 < x := by linarith
  have a : 0 < x-1 := by linarith
  have b : 0 ≤ x-2 := by linarith
  have l : stepDefect x (secondQ x) ≤ stepDefect x q :=
    by
      unfold stepDefect
      exact sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub_left t _) (by positivity)) le_rfl
  refine le_trans ?_ l
  unfold stepDefect secondQ
  field_simp
  linarith

theorem step_mesh_loss (v : 2 ≤ x) (pl : P < 1)
    (t : q ≤ widthQ x) (m : 1 ≤ P*x^2*(1-q)) :
    1-P ≤ 1/x + stepDefect x q := by
  have n : 0 < x := by linarith
  have a : 0 < x-1 := by linarith
  have z := step_defect_nn v t
  have g : widthP x ≤ P*(1+stepDefect x q) := by
    unfold widthP widthTop stepDefect
    field_simp
    linarith only [mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ x*(x-1)+1)]
  have l := (width_pp (by linarith : 1 < x)).2.2.2
  linarith only [l,g,mul_le_of_le_one_left z pl.le]

theorem step_row_mesh {V : Type} [Fintype V] [Nonempty V] {R : (Fin 2 → V) → Prop}
    (hp : 0 < P) (e : Paths.density (uniformPair V) R = P) (i : V)
    (t : rowMass (uniformPair V) R i < P) :
    1 ≤ P*(Fintype.card V:ℝ)^2*(1-rowMass (uniformPair V) R i/P) := by
  let n := Fintype.card V
  have u : 0 < (n:ℝ) := by unfold n; positivity
  let a := Fintype.card { y // hit R y i }
  have x : rowMass (uniformPair V) R i = (a:ℝ)/n := mass_uniform _
  rw [x] at t ⊢
  have k : ((occupied R).card:ℝ) = P*n^2 := (uniform_count R).trans (by rw [e])
  have y : a*n < (occupied R).card := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [k,Nat.cast_mul,sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ u).mp t) u
  have w : (a:ℝ)*n+1 ≤ P*n^2 := by rw [← k]; exact_mod_cast y
  change 1 ≤ P*(n:ℝ)^2*(1-a/(n:ℝ)/P)
  rw [mul_sub,mul_one,mul_comm P,mul_assoc,mul_div_cancel₀ _ hp.ne',sq,mul_assoc _ _ ((a:ℝ)/(n:ℝ)),
    mul_div_cancel₀ _ u.ne']
  linarith only [w]

end FormalResearch.Discrete.Paths.Fan
