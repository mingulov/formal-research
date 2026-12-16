import FormalResearch.Discrete.FanRimJump

/-!
# Any proposed constant gap fails at all sufficiently large widths
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

variable {m : ℕ}

theorem rim_growth (t : 1 ≤ x) (n : 1 ≤ s) (f : 4*s^2 ≤ x) : s ≤ gaugeIndex x := by
  have p := zero_lt_one.trans_le t
  have q := zero_lt_one.trans_le n
  have i := log_le_sub_one_of_pos (by positivity : 0 < x/(2*s))
  rw [log_div p.ne' (by positivity)] at i
  have g := log_le_sub_one_of_pos (by positivity : 0 < 2*s)
  rw [gaugeIndex,le_div_iff₀ (by have := log_nonneg t;positivity)]
  linarith only [mul_le_mul_of_nonneg_right i q.le,mul_le_mul_of_nonneg_right g q.le,
    div_mul_cancel₀ x (by positivity : (2:ℝ)*s ≠ 0),f,q]

/-- For any proposed fixed ratio the cap change defeats it at
every sufficiently large long width and logarithmic copy counts. -/
theorem rim_separate (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (p : 3 ≤ m) (u : m+1=2^U.card)
    (n : 1 ≤ s) (g : (3*m+2)*D*rimSlope U.card m < s)
    (b : 8*(m:ℝ)^2*U.card*s^2 ≤ W.card)
    (d : (2*(m:ℝ)+3)*U.card*log W.card ≤ J.card) :
    ∃ C, SpreadAt A (m+1) (1/2) C ∧
      ∃ p : Fin 2 → Law (CuspLetter m), (∀ i z, 0 < (p i).p z) ∧
        Paths.density p (cuspRel m)=1/2 ∧ ¬Atomic A p (cuspRel m) (D*C) := by
  let L := cuspLevel U.card W.card m
  obtain ⟨h,j,_,_⟩ := cusp_level p a r.size (L:=L) rfl
  have i := zero_lt_one.trans_le h
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ap : (0:ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have t : s ≤ L := by
    refine rim_growth (le_max_left _ _) n (le_trans ?_ (le_max_right _ _))
    rw [le_div_iff₀ (by positivity)]
    linarith only [b]
  have f := (mul_le_mul_of_nonneg_left (log_le_log i j)
    (by positivity : 0 ≤ (2*(m:ℝ)+3)*U.card)).trans d
  obtain ⟨v,p,x,y,z⟩ := rim_jump r a p u (L:=L) rfl f
  refine ⟨_,v,p,x,y,fun k => ?_⟩
  have w := pow_le_pow_right₀ h a
  linarith only [z _ k,w,mul_lt_mul_of_pos_right (g.trans_le t) i]

end FormalResearch.Discrete.Paths.Fan
