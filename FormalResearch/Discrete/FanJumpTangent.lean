import FormalResearch.Discrete.FanJumpCount

/-!
# Tangency at every possible retained fraction

Use one common tangent for all rows, then pay the linear term
by extending an optimal law.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)} {d k : ℕ}
variable {t : ℝ}

theorem extend_tangent (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (h : 0 < W) (w : W ≤ 1) (e : Paths.density p R = P)
    (a : Atomic (crop D J) p R W⁻¹) (z : 0 ≤ t) :
    ((J.card:ℝ)+1)*t*W ≤ (J.card:ℝ)*instanceRetention D p R + t^(J.card+1)*tagCount p P := by
  obtain ⟨ν,v,b⟩ := a
  rw [e] at b
  let μ := ν.map (fun x => x 1 i)
  have f (x : V) : ((J.card:ℝ)+1)*t*(W*μ.p x) ≤
      (J.card:ℝ)*(W*μ.p x*tagRatio p R P x) + t^(J.card+1)*tagWeight p P x :=
    jump_tangent (mul_nonneg h.le (μ.nn x))
      (le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le))
      (le_min zero_le_one (div_nonneg ((p 1).nn _) hp.le)) z
      (tag_clipped (smaller_star r g) hp h w v b x)
  have m : W * μ.av (tagRatio p R P) ≤ instanceRetention D p R := by
    unfold μ
    rw [Law.av_map]
    exact extension_retention r g hj hp h e v b
  have y := sum_le_sum (s:=univ) (fun x _ => f x)
  simp only [mul_assoc, sum_add_distrib,← mul_sum,Law.total,mul_one] at y
  unfold Law.av at m
  rw [tagCount]
  rw [mul_assoc]
  exact y.trans (add_le_add_left (mul_le_mul_of_nonneg_left m (by positivity)) _)

theorem jump_line (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (z : 0 ≤ t) :
    ((d:ℝ)+1)*t*starMass d p R ≤ (d:ℝ)*starMass (d+1) p R + t^(d+1)*tagCount p P := by
  let D := starCopies 1 (d+1)
  let i : Fin 1 ⊕ Fin 1 × Fin (d+1) := Sum.inl 0
  let K := children D i
  have r : Rectangle D {i} K := Fan.one_copy (show 0 < d+1 by omega)
  obtain ⟨j,hj⟩ := r.2.1
  let J := K.erase j
  have s : Rectangle D {i} (insert j J) := by unfold J; rwa [insert_erase hj]
  have c : J.card = d := by rw [show J = K.erase j by rfl,card_erase_of_mem hj,
    show K.card = d+1 from copies_active (0:Fin 1) (d+1),Nat.add_sub_cancel]
  have g : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨w,_,v⟩ := single_price hd hp pl e
  have a := star_mono (Fan.one_copy (by omega : 0 < d)) (smaller_star s g)
    (by rw [copies_active,c]) (hp.trans_eq e.symm) v
  have m := extend_tangent s g (notMem_erase _ _) hp w (star_copy_value hd hp pl e).2.1 e a z
  rw [c] at m
  exact m

end FormalResearch.Discrete.Paths.Fan
