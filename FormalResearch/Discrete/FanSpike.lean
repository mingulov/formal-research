import FormalResearch.Discrete.FanStep

/-!
# A relative tail bound

At the scale of the missing density, exceptional tuples induce
large projected loads independently of the size of that density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def spike (η a q : ℝ) : ℝ := if (1+η)*a < q-1 then 1 else 0

def edgeTol (s : ℕ) (η : ℝ) := η/s

theorem tol_pos (hs : 1 ≤ s) (hη : 0 < η) : 0 < edgeTol s η :=
  div_pos hη (by positivity)

theorem tol_le (hs : 1 ≤ s) (hη : 0 < η) : edgeTol s η ≤ η :=
  div_le_self hη.le (by exact_mod_cast hs)

theorem spike_mass (hs : 1 ≤ U.card) (hp : 0 < Paths.density p R)
    (pl : Paths.density p R < 1) (hη : 0 < η) (h : η ≤ 1) (d : ℕ)
    (small : normal d p R U ≤ (edgeTol U.card η ^ 2)^U.card) :
    (iid I (p 1)).av (fun x =>
      spike η (stepAt U.card (Paths.density p R)) (ratioAt p R U x)) ≤
      edgeTol U.card η * normal d p R U := by
  let a := stepAt U.card (Paths.density p R)
  let b := edgeTol U.card η
  let Z := normal d p R U
  let f (x : I → V) := spike η a (ratioAt p R U x)
  let w (i : I) (x : I → V) := refresh (p 1) {i} (loadAt d p R U) x / b
  have p₀ : 0 < a := step_pos _ hp pl
  have bp : 0 < b := tol_pos hs hη
  have bl : b ≤ 1 := (tol_le hs hη).trans h
  have zp : 0 ≤ Z := av_nn _ (loadAt_nn _ _ _ _)
  have fq (x : I → V) : 0 ≤ f x := by unfold f spike; split <;> norm_num
  have nw (i : I) (_ : i ∈ U) (x : I → V) : 0 ≤ w i x :=
    div_nonneg (refresh_nn _ _ (loadAt_nn _ _ _ _) _) bp.le
  rcases hs.eq_or_lt with one|two
  · have e (x : I → V) : f x = 0 := by
      unfold f spike
      rw [if_neg]
      refine not_lt.mpr ((ratio_ceiling hp U x).trans ?_)
      exact mul_le_mul_of_nonneg_right (by rw [← one,Nat.cast_one]; linarith) p₀.le
    change (iid I (p 1)).av f ≤ b * Z
    rw [show f = (fun _ => 0) by funext x; exact e x, Law.av_const]
    exact mul_nonneg bp.le zp
  have see : Sees U f := by
    intro x y g
    simp only [f,ratio_sees p R U x y g]
  have miss (i : I) (_ : i ∈ U) : Sees (U.erase i) (w i) := by
    intro x y g
    simp only [w,shift_sees p R U d i x y g]
  have z (x : I → V) : f x ^ (U.card-1) ≤ ∏ i ∈ U, w i x := by
    unfold f spike
    split
    · rename_i e
      rw [one_pow]
      apply one_le_prod
      intro i _
      unfold w
      rw [one_le_div bp]
      have g : (1+η)*a < a*(1+U.card*refresh (p 1) {i} (loadAt d p R U) x) :=
        e.trans_le (step_refresh hp U x i d)
      unfold b edgeTol
      rw [div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ p₀
      linarith only [g]
    rw [zero_pow (by omega : U.card-1 ≠ 0)]
    exact prod_nonneg (fun i hi => nw i hi x)
  have l := loomis_whitney (p 1) two fq see nw miss z
  have k (i : I) (_ : i ∈ U) : (iid I (p 1)).av (w i) = Z/b := by
    change (iid I (p 1)).av (fun x => _ / _) = _
    simp only [Law.av,← mul_div_assoc,← sum_div]
    exact congrArg (fun r => r/b) (refresh_average (p 1) {i} (loadAt d p R U))
  rw [prod_congr rfl k,prod_const,div_pow] at l
  apply (pow_le_pow_iff_left₀ (av_nn (iid I (p 1)) fq) (mul_nonneg bp.le zp)
    (by omega : U.card-1 ≠ 0)).mp
  refine l.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have m : Z ≤ b^(U.card-1)*b^U.card := by
    have q : Z ≤ (b^2)^U.card := small
    rw [sq,mul_pow] at q
    exact q.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one bp.le bl (Nat.sub_le U.card 1)) (by positivity))
  change Z ^ U.card ≤ (b * Z) ^ (U.card-1) * _
  rw [mul_pow,mul_right_comm,show Z^U.card = Z*Z^(U.card-1) by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ U.card)]]
  exact mul_le_mul_of_nonneg_right m (by positivity)

end FormalResearch.Discrete.Paths.Fan
