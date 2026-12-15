import FormalResearch.Discrete.FanBridgeDense

/-!
# Sparse central trees: clipped row and column multipliers
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

/-- The row and column multipliers after pinning leaves. -/
def brushL (s : ℕ) (P r : ℝ) (t : ℕ) := P^t * r^(1-t) / max (P^s) r

def brushG (s : ℕ) (P D : ℝ) (k : ℕ) := P^k * D^(s-1-k) / (max P D)^(s-1)

def brushTilt (s : ℕ) (P : ℝ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (x y : V) :=
  (P * max (P^s) (brushRow R (p 0) x) * max P (brushCol R (p 1) y) ^ (s-1))⁻¹

variable {r D : ℝ}

theorem brush_tilt_nonneg (hp : 0 < P) (s : ℕ) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (x y : V) : 0 ≤ brushTilt s P p R x y := by
  unfold brushTilt
  positivity

theorem brush_decompose (hp : 0 < P) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (s t k : ℕ) (x y : V) :
    P * brushBill s P p R (brushTilt s P p R) t k x y =
    brushMark R x y * brushL s P (brushRow R (p 0) x) t *
      brushG s P (brushCol R (p 1) y) k := by
  unfold brushBill brushTilt brushL brushG
  have a : 0 < max (P^s) (brushRow R (p 0) x) := by positivity
  have b : 0 < max P (brushCol R (p 1) y) := by positivity
  field_simp

theorem brush_L_nn (hp : 0 < P) (hr : 0 ≤ r) (s t : ℕ) : 0 ≤ brushL s P r t := by
  unfold brushL
  positivity

theorem brush_L_zero (hp : 0 < P) (s : ℕ) (r : ℝ) : brushL s P r 0 ≤ 1 := by
  simp only [brushL,pow_zero,one_mul,Nat.sub_zero,pow_one]
  exact (div_le_one (by positivity)).2 (le_max_right _ _)

theorem brush_L_switch (s : ℕ) (P r : ℝ) :
    brushL s P r 1 * r = P * brushL s P r 0 := by
  simp only [brushL,pow_one,Nat.sub_self,pow_zero,mul_one,Nat.sub_zero,one_mul]
  ring

theorem brush_L_price (hs : 2 ≤ s) (P r : ℝ) :
    P^(s-1) * brushL s P r 1 = P^s / max (P^s) r := by
  simp only [brushL,pow_one,Nat.sub_self,pow_zero,mul_one,← mul_div_assoc,
    ← pow_succ,Nat.sub_add_cancel (show 1 ≤ s by omega)]

theorem brush_L_one (hs : 2 ≤ s) (hp : 0 < P) (hr : r ≤ 1) :
    P^(s-1) * brushL s P r 1 ≤ 1-r+P^s := by
  rw [brush_L_price hs]
  rcases le_total r (P^s) with u|u
  · rw [max_eq_left u,div_self (pow_pos hp _).ne']
    linarith
  rw [max_eq_right u]
  apply (div_le_iff₀ ((pow_pos hp _).trans_le u)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr u)]

theorem brush_L_full (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1) (ht : t ≤ 1) (r : ℝ) :
    P^(s-1) * brushL s P r t ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with z|z
  · subst t
    exact (mul_le_of_le_one_right (by positivity) (brush_L_zero hp s r)).trans
      (pow_le_one₀ hp.le pl)
  rw [show t=1 by omega,brush_L_price hs]
  exact (div_le_one (by positivity)).2 (le_max_left _ _)

theorem brush_G_bounds (hp : 0 < P) (hD : 0 ≤ D) (hk : k ≤ s-1) :
    0 ≤ brushG s P D k ∧ brushG s P D k ≤ 1 := by
  unfold brushG
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  have a := pow_le_pow_left₀ hp.le (le_max_left P D) k
  have b := pow_le_pow_left₀ hD (le_max_right P D) (s-1-k)
  refine (mul_le_mul a b (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le hk]

end FormalResearch.Discrete.Paths.Fan
