import FormalResearch.Discrete.FanResponse

/-!
# An exceptional-set estimate independent of the alphabet

Bound the *mass* of the exceptional tuples under the common
score. Their probability alone would lose an exponential in s.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def overflow (η P x : ℝ) := if 1+4*η < P*x then x else 0

theorem shift_bound {z : ℝ} (hη : 0 < η) (h : η ≤ 1/8) (hp : 0 < P) (pl : P ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ η^4)
    (g : η*P*(1-η)*x ≤ η*(y+1)+z) :
    overflow η P x ≤ y/(η*P) ∧ (overflow η P x = 0 ∨ 1 ≤ overflow η P x) := by
  unfold overflow
  split
  · rename_i e
    have q : η^4 ≤ η^2 := pow_le_pow_of_le_one hη.le (by linarith) (by decide)
    have u : (1-2*η)*(P*x) ≥ 1+η := by
      have a := mul_le_mul_of_nonneg_left e.le (by linarith : 0 ≤ 1-2*η)
      linarith only [a,mul_nonneg hη.le (show 0 ≤ 1-8*η by linarith)]
    refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,
      Or.inr (by linarith [mul_le_of_le_one_left hx pl])⟩
    apply le_of_mul_le_mul_left _ hη
    linarith only [g,hz,q,mul_le_mul_of_nonneg_left u hη.le]
  exact ⟨by positivity,Or.inl rfl⟩

theorem overflow_small (hs : 2 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R)
    (hη : 0 < η) (h : η ≤ 1/8)
    (small : normal d p R U ≤ (η^2 * Paths.density p R)^U.card) :
    (iid I (p 1)).av (fun x => overflow η (Paths.density p R) (ratioAt p R U x)) ≤
      η * normal d p R U := by
  let P := Paths.density p R
  let Z := normal d p R U
  let f (x : I → V) := overflow η P (ratioAt p R U x)
  let w (i : I) (x : I → V) := refresh (p 1) {i} (loadAt d p R U) x / (η*P)
  have pl : P ≤ 1 := Law.mass_one _ _
  have zp : 0 < Z := normal_pos hd hp U
  have Pp : 0 < P := hp
  have fq (x : I → V) : 0 ≤ f x := by
    unfold f overflow
    split
    · exact ratio_nonneg _ _ _ _
    exact le_rfl
  have q (i : I) (x : I → V) := refresh_nn (p 1) {i} (loadAt_nn d p R U) x
  have nw (i : I) (_ : i ∈ U) (x : I → V) : 0 ≤ w i x := div_nonneg (q i x) (by positivity)
  have see : Sees U f := by
    intro x y g
    simp only [f,ratio_sees p R U x y g]
  have miss (i : I) (_ : i ∈ U) : Sees (U.erase i) (w i) := by
    intro x y g
    simp only [w,shift_sees p R U d i x y g]
  have tz : Z/P^U.card ≤ η^4 := by
    have a : Z ≤ (η^2 * P)^U.card := small
    rw [mul_pow,← pow_mul] at a
    exact ((div_le_iff₀ (by positivity)).mpr a).trans
      (pow_le_pow_of_le_one hη.le (by linarith) (by omega))
  have g (i : I) (x : I → V) : f x ≤ w i x ∧ (f x = 0 ∨ 1 ≤ f x) :=
    shift_bound hη h Pp pl (ratio_nonneg _ _ _ _) (q i x) tz (response_shift hs hd hp hη x i)
  have z (x : I → V) : f x ^ (U.card-1) ≤ ∏ i ∈ U, w i x := by
    obtain ⟨j,_⟩ := card_pos.mp (by omega : 0 < U.card)
    rcases (g j x).2 with e|e
    · rw [e,zero_pow (by omega : U.card-1 ≠ 0)]
      exact prod_nonneg (fun i hi => nw i hi x)
    refine le_trans (pow_le_pow_right₀ e (Nat.sub_le U.card 1)) ?_
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => fq x) (fun i _ => (g i x).1)
  have b := loomis_whitney (p 1) hs fq see nw miss z
  have k (i : I) (_ : i ∈ U) : (iid I (p 1)).av (w i) = Z/(η*P) := by
    change (iid I (p 1)).av (fun x => _ / _) = _
    simp only [Law.av,← mul_div_assoc,← sum_div]
    exact congrArg (fun r => r/(η*P)) (refresh_average (p 1) {i} (loadAt d p R U))
  rw [prod_congr rfl k,prod_const,div_pow] at b
  apply (pow_le_pow_iff_left₀ (av_nn (iid I (p 1)) fq) (mul_nonneg hη.le zp.le)
    (by omega : U.card-1 ≠ 0)).mp
  refine b.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have m : Z ≤ η^(U.card-1)*(η*P)^U.card := by
    have a : Z ≤ (η^2 * P)^U.card := small
    rw [show η^2 * P = η*(η*P) by ring,mul_pow] at a
    exact a.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hη.le (by linarith) (Nat.sub_le U.card 1)) (by positivity))
  change Z ^ U.card ≤ (η * Z) ^ (U.card-1) * _
  rw [mul_pow,mul_right_comm,show Z^U.card = Z*Z^(U.card-1) by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ U.card)]]
  exact mul_le_mul_of_nonneg_right m (by positivity)

end FormalResearch.Discrete.Paths.Fan
