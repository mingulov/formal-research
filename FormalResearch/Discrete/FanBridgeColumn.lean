import FormalResearch.Discrete.FanBridgeTilt

/-!
# Pinned and unpinned contributions of a column
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

variable {D : ℝ}

def brushCut (P D : ℝ) := min 1 (D/P)
def brushExc (P D : ℝ) := D/P - brushCut P D

theorem brush_cut_nn (hp : 0 < P) (hD : 0 ≤ D) : 0 ≤ brushCut P D :=
  le_min zero_le_one (div_nonneg hD hp.le)

theorem brush_G_exact (hs : 2 ≤ s) (hp : 0 < P) (D : ℝ) :
    brushG s P D 0 * D = P * (brushCut P D ^ s + brushExc P D) := by
  unfold brushG brushExc brushCut
  simp only [Nat.sub_zero,pow_zero,one_mul]
  rcases le_total D P with a|a
  · rw [max_eq_left a,min_eq_right ((div_le_one hp).2 a),sub_self,add_zero,
      ← div_pow,show (D/P)^s = (D/P)^(s-1)*(D/P) by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s)]]
    field_simp
  rw [max_eq_right a,min_eq_left ((one_le_div hp).2 a),
    div_self (pow_pos (hp.trans_le a) _).ne',one_mul,one_pow,show 1+(D/P-1) = D/P by ring]
  field_simp

theorem brush_G_untouched (hs : 2 ≤ s) (hp : 0 < P) (hD : 0 ≤ D) :
    brushG s P D 0 ≤ brushCut P D := by
  have b := (brush_G_bounds hp hD (show 0 ≤ s-1 by omega)).2
  rcases le_total D P with q|q
  · unfold brushCut brushG
    simp only [pow_zero,one_mul,Nat.sub_zero,min_eq_right ((div_le_one hp).2 q),
      max_eq_left q,← div_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hD hp.le)
      ((div_le_one hp).2 q) (show 1 ≤ s-1 by omega)
  exact le_min b (b.trans ((one_le_div hp).2 q))

theorem brush_G_price (hp : 0 < P) (hD : 0 ≤ D) (hk : k ≤ s-1) (a : 1 ≤ k) :
    brushG s P D k * D ≤ P * brushCut P D := by
  unfold brushCut
  rw [mul_min_of_nonneg _ _ hp.le,mul_one,mul_div_cancel₀ _ hp.ne']
  refine le_min ?_ (mul_le_of_le_one_left hD (brush_G_bounds hp hD hk).2)
  unfold brushG
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← pow_succ,
    show P^k = P * P^(k-1) by rw [← pow_succ',Nat.sub_add_cancel a],mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have q := pow_le_pow_left₀ hp.le (le_max_left P D) (k-1)
  have v := pow_le_pow_left₀ hD (le_max_right P D) (s-1-k+1)
  refine (mul_le_mul q v (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,show k-1+(s-1-k+1)=s-1 by omega]

theorem brush_G_pinned (hp : 0 < P) (hD : 0 ≤ D) (dl : D ≤ 1)
    (hk : k ≤ s-1) (a : 1 ≤ k) :
    brushG s P D k ≤ 1-P*brushExc P D := by
  unfold brushExc brushCut
  rcases le_total D P with r|r
  · rw [min_eq_right ((div_le_one hp).2 r),sub_self,mul_zero,sub_zero]
    exact (brush_G_bounds hp hD hk).2
  rw [min_eq_left ((one_le_div hp).2 r),mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
  have g := brush_G_price hp hD hk a
  rw [brushCut,min_eq_left ((one_le_div hp).2 r),mul_one] at g
  apply le_of_mul_le_mul_right _ (hp.trans_le r)
  linarith only [g,mul_nonneg (sub_nonneg.mpr dl) (sub_nonneg.mpr r)]

end FormalResearch.Discrete.Paths.Fan
