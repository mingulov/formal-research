import FormalResearch.Discrete.FanGameUniform

/-!
# A simultaneous price and overlap estimate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {u t : ℝ} {M : ℕ} {q : Law V} {f : V → ℝ}

theorem game_heavy (hp : 0 < t) (l : t ≤ P)
    (size : Fintype.card V ≤ M) (m : P ≤ q.av f) (z : ∀ y, f y ≤ 2) :
    ∃ y, P-t ≤ f y ∧ t ≤ 2*M*q.p y := by
  let H (y) := P-t ≤ f y
  have w : q.av f ≤ P-t + 2*q.mass H := by
    rw [Law.mass,← Law.av_scale]
    conv_rhs => lhs; rw [← q.av_const (P-t)]
    rw [← Law.av_add]
    apply q.av_le
    intro y
    by_cases v : H y
    · simp only [v,↓reduceIte]
      linarith only [l,z y]
    simp only [v,↓reduceIte,mul_zero,add_zero]
    exact (lt_of_not_ge v).le
  obtain ⟨y,h,a⟩ := spread_max size (show 0 < q.mass H by linarith only [m,w,hp])
  exact ⟨y,h,by linarith only [a,m,w]⟩

theorem game_decay (hp : 0 < P) (pl : P < 1) (nb : 1 ≤ b) {y : V}
    (x : P/(2*b) ≤ 2*M*q.p y) :
    P^b ≤ (1+4*(M:ℝ)/(P*(1-P)))*q.p y := by
  have h := overlap_decay (sub_pos.mpr pl).le (by linarith only [hp]) b
  rw [sub_sub_cancel] at h
  have z : 0 < 1-P := by linarith
  have n := q.nn y
  rw [div_le_iff₀ (by positivity)] at x
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine le_trans ?_ (le_add_of_nonneg_left n)
  rw [le_div_iff₀ (by positivity)]
  have u : (b:ℝ)*(1-P)*P^b ≤ 1 := by linarith only [h,pow_pos hp b]
  have a := mul_le_mul_of_nonneg_right x (show 0 ≤ P^b*(1-P) by positivity)
  linarith only [a,mul_le_mul_of_nonneg_left u (show 0 ≤ 4*(M:ℝ)*q.p y by positivity)]

theorem game_hub (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (k : P*u ≤ 2*P-1) (nb : 1 ≤ b)
    (v : 0 < δ) (l : 1/δ ≤ b)
    (m : ∀ B : V → Prop, gameMargin R B P u δ) :
    ∃ x y, R (sides x y) ∧ u ≤ brushRow R (p 0) x ∧ δ ≤ M*(p 1).p x ∧
      P ≤ (1+1/(b:ℝ))*brushCol R (p 1) y ∧
      P^b ≤ (1+4*(M:ℝ)/(P*(1-P)))*(p 0).p y := by
  let B (x : V) := brushRow R (p 0) x < u
  have z (x) (g : B x) : brushRow R (p 0) x ≤ u := le_of_lt g
  obtain ⟨f,c,h⟩ := m B (p 1) (game_bad_mass hp pl k z ((brush_means p R).1.trans e))
  let W (y) := brushCol R (p 1) y - f y
  have mean : P ≤ (p 0).av W := by
    unfold W
    rw [Law.av_sub,(brush_means p R).2,e]
    linarith only [c.mean _ z]
  have maxW (y) : W y ≤ 2 := by
    unfold W
    linarith only [(brush_col (R:=R) (p 1) y).2,c.floor y]
  have t : P/(2*b) ≤ P/2 := div_le_div_of_nonneg_left hp.le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast nb))
  obtain ⟨y,g,a⟩ := game_heavy (by positivity : 0 < P/(2*b)) (by linarith) size mean maxW
  have d : P/(2*b) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ v] at l
    linarith only [pl,l]
  obtain ⟨r,o⟩ := h y ((sub_le_sub_left d P).trans g)
  obtain ⟨x,⟨w,j⟩,s⟩ := spread_max size (v.trans_le o)
  refine ⟨x,y,j,le_of_not_gt w,o.trans s,?_,game_decay hp pl nb a⟩
  unfold W at g
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  have n : P/2 ≤ brushCol R (p 1) y := by linarith only [t,r,g]
  have u := div_le_div_of_nonneg_right n (Nat.cast_nonneg b)
  rw [div_div] at u
  linarith only [u,r,g]

end FormalResearch.Discrete.Paths.Fan
