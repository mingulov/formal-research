import FormalResearch.Discrete.FanJumpDensity

/-!
# All prices of a single tagged table

The multiplicities need not be rounded estimates. The density
uses the actual number of cells, including the tagged rows.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d : ℕ} {n H S C T L : ℝ} {p : Fin 2 → Law (JumpLabel N)}

structure JumpRoom (n N H S C T L : ℝ) : Prop where
  pos : 0 < L
  small : L < n
  first : H ≤ L
  main : S ≤ L
  tag : T ≤ L
  thick : L ≤ C
  firstSpace : L ≤ n-S-N*T
  mainSpace : L ≤ n-H-N*C

theorem jump_bills (a : JumpBlocks p n H S C T) (r : JumpRoom n N H S C T L) (d : ℕ) :
    ∑ v, tagBill p (jumpTable N) (L/n) d v = jumpCurve N H S T L d := by
  have y := r.pos.trans r.small
  have z := div_pos r.pos y
  have eq (b : ℝ) : b/n/(L/n) = b/L := by field_simp [r.pos.ne']
  have u : 1 ≤ 1/(L/n) := (one_le_div z).mpr (div_le_one_of_le₀ r.small.le y.le)
  have f : ∀ v, tagBill p (jumpTable N) (L/n) d v =
      jumpVector N (H/L) ((S/L)^d) ((T/L)^d) v := by
    intro v
    rw [tagBill,tagRatio,tagWeight,jump_rows a,a.1]
    rcases v with v|(v|v)
    · simp only [jumpVector,eq,min_eq_left u,min_eq_right ((div_le_one r.pos).mpr r.first),
        one_pow,mul_one]
    · simp only [jumpVector,eq,min_eq_right ((div_le_one r.pos).mpr r.main),
        min_eq_left ((one_le_div r.pos).mpr r.mainSpace),one_mul]
    simp only [jumpVector,eq,min_eq_right ((div_le_one r.pos).mpr r.tag),
      min_eq_left ((one_le_div r.pos).mpr r.thick),one_mul]
  rw [sum_congr rfl (fun v _ => f v),jump_sum,nsmul_eq_mul,jumpCurve,add_assoc]

theorem jump_curve (a : JumpBlocks p n H S C T) (r : JumpRoom n N H S C T L)
    (e : Paths.density p (jumpTable N) = L/n) (hd : 2 ≤ d) :
    starMass d p (jumpTable N) = min 1 (jumpCurve N H S T L d) := by
  have y := r.pos.trans r.small
  rw [bill_exact hd (div_pos r.pos y) ((div_lt_one y).mpr r.small) e
      (jump_dedicated a y r.pos r.firstSpace),jump_bills a r]

end FormalResearch.Discrete.Paths.Fan
