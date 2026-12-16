import FormalResearch.Discrete.FanSpreadLog

/-!
# Unit-width repetitions force a second scale even on two letters
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem spread_or {q : ℝ} (r : ClusterRows A U W J i j)
    (a : U.card = 1) (hp : 0 < P) (pl : P < 1) (n : 0 ≤ q) (u : q ≤ 1)
    (g : FiniteAt A 2 P C) :
    P ≤ C*(universalShare P q + P*q^J.card) := by
  obtain ⟨l,v,m⟩ := share_spec hp pl n u
  let α := coin (universalShare P q) l v
  let β := coin (P*q) (mul_nonneg hp.le n) ((mul_le_of_le_one_right hp.le u).trans pl.le)
  have e : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact m
  have h := (or_covers (cluster_repeats r) r.nonempty hp e (g (by simp) _ _ e)).1
  simpa only [a,pow_one,show α.p true = universalShare P q by rfl,
    show β.p true = P*q by rfl,mul_div_cancel_left₀ _ hp.ne'] using h

/-- When a=1 the obstruction is already visible on the repeated rows;
the degree must stay bounded at the complementary-density scale. -/
theorem spread_one_cost (r : ClusterRows A U W J i j)
    (a : U.card = 1) (hp : 0 < P) (c : 1 ≤ C) (g : FiniteAt A 2 P C) :
    (J.card:ℝ)*(1-P) ≤ 8*C^2 := by
  rcases lt_or_ge P 1 with pl|pl
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr pl)).trans
      (by positivity)
  let x := (1-P)/(4*C)
  have n : 0 < x := div_pos (sub_pos.mpr pl) (by positivity)
  have l : x ≤ 1 := (div_le_one (by positivity : 0 < 4*C)).mpr (by linarith)
  have y := spread_or r a hp pl (sub_nonneg.mpr l) (sub_le_self _ n.le) g
  have f : C*universalShare P (1-x) ≤ P/4 := by
    have b : 0 < 1-P*(1-x) := by linarith only [pl,mul_pos hp n]
    have t : x*(4*C) = 1-P := div_mul_cancel₀ _ (by positivity)
    rw [universalShare,← mul_div_assoc,div_le_iff₀ b]
    linarith only [congrArg (fun z => P*z) t,mul_nonneg (sq_nonneg P) n.le]
  have v : 1 ≤ 2*C*(1-x)^J.card := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [y,f,hp]
  have k := mul_le_mul_of_nonneg_left (overlap_decay n.le (sub_nonneg.mpr l) J.card)
    (zero_le_one.trans c)
  have b : (J.card:ℝ)*x ≤ 2*C := by
    linarith only [k,mul_le_mul_of_nonneg_left v
      (show 0 ≤ 1+(J.card:ℝ)*x by positivity)]
  unfold x at b
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  linarith only [b]

end FormalResearch.Discrete.Paths.Fan
