import FormalResearch.Discrete.FanOverlapCut

/-!
# Truncated shared moments recover the missing factor of the overlap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapMoment (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (b t : ℕ) :=
  (p 0).av (fun y => if overlapCut θ P b (brushCol R (p 1) y) then
    brushCol R (p 1) y ^ t else 0)

theorem overlap_line (n : 1 ≤ t) (h : t ≤ b) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) {d : ℝ} (nd : 0 ≤ d) :
    P^t * (θ*t/b) + (t:ℝ)*P^(t-1)*(d-P) ≤
      if overlapCut θ P b d then d^t else 0 := by
  have bt : (t:ℝ) ≤ b := by exact_mod_cast h
  have z : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  split
  · have c : θ*t/b ≤ 1 := (div_le_one z).mpr
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith : θ ≤ 1)).trans bt)
    linarith only [tangent hp.le nd t,mul_le_of_le_one_right (pow_nonneg hp.le t) c]
  rename_i y
  have g := lt_of_not_ge (show ¬ P*(1-θ/b) ≤ d from y)
  have a := mul_le_mul_of_nonneg_left g.le (show 0 ≤ (t:ℝ)*P^(t-1) by positivity)
  rw [show P^t = P^(t-1)*P by rw [← pow_succ,Nat.sub_add_cancel n]]
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a]

theorem overlap_moment (n : 1 ≤ t) (h : t ≤ b) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) (e : Paths.density p R = P) :
    P^t * (θ*t/b) ≤ overlapMoment p R θ P b t := by
  have g := (p 0).av_le (fun y => overlap_line n h w l hp (brush_col (R:=R) (p 1) y).1)
  rw [Law.av_add,Law.av_const,Law.av_scale,Law.av_sub,(brush_means p R).2,e,
    Law.av_const,sub_self,mul_zero,add_zero] at g
  exact g

theorem overlap_rich (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2)
    (hp : 0 < P) (e : Paths.density p R = P) :
    θ*P^a ≤ (p 0).mass (fun y => overlapCut θ P a (brushCol R (p 1) y)) := by
  have j := overlap_moment n le_rfl w l hp e
  rw [mul_div_cancel_right₀ _ (by positivity : (a:ℝ) ≠ 0),mul_comm] at j
  refine j.trans ?_
  apply Law.av_le
  intro y
  split
  · exact pow_le_one₀ (brush_col _ _).1 (brush_col _ _).2
  exact le_rfl

theorem overlap_supply (n : 1 ≤ t) (ta : t ≤ a) (ab : a ≤ b) (w : 0 < θ)
    (l : θ ≤ 1/2) (hp : 0 < P) (e : Paths.density p R = P)
    (c : 0 < K) (bnd : (b:ℝ)*P^(a-t) ≤ K*t) :
    θ/K*P^a ≤ overlapMoment p R θ P b t := by
  have j := overlap_moment n (ta.trans ab) w l hp e
  have v : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine le_trans ?_ j
  rw [show P^a = P^(a-t)*P^t by rw [← pow_add,Nat.sub_add_cancel ta],
    ← mul_assoc,mul_comm (P^t)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ c v]
  linarith only [mul_le_mul_of_nonneg_left bnd w.le]

end FormalResearch.Discrete.Paths.Fan
