import FormalResearch.Discrete.PackedPivotPair

/-!
# Recovering the slope and center from two power sums
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev DefectSlope (K : Type) [Field K] := {a : K // a^16=1}

variable {K : Type} [Field K] {u : Kˣ} {m : ℕ}

def defectScale (a : DefectSlope K) := -a.val^13

theorem defect_scale (a : DefectSlope K) : -(defectScale a)^5=a.val := by
  calc
    _ = (a.val^16)^4*a.val := by unfold defectScale;ring
    _ = _ := by rw [a.property,one_pow,one_mul]

theorem defect_nonzero (a : DefectSlope K) : defectScale a≠0 := by
  have p : a.val≠0 := by intro h;have t:=a.property;simp [h] at t
  exact neg_ne_zero.mpr (pow_ne_zero _ p)

theorem defect_row (e : m<10) (v : K) :
    pivotRow m v=v^(m-5)*(m.choose 5 : K) := by
  rw [pivotRow,sum_eq_single_of_mem 1 (mem_Icc.mpr (by decide : 1≤1 ∧ 1≤16)),mul_one]
  intro j h d
  have t := (mem_Icc.mp h).1
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

variable [CharP K 3]

theorem defect_moments (r : orderOf u=5) (a : DefectSlope K) (v : K) :
    (∑ i, (defectScale a*pivotSeed u i+v)^5)=a.val ∧
    (∑ i, (defectScale a*pivotSeed u i+v)^8)= -a.val*v^3 := by
  let z := defectScale a
  have g : z ≠ 0 := defect_nonzero a
  have e (m : ℕ) (b : m<10) :
      ∑ i, (z*pivotSeed u i+v)^m= -(z^m*(v/z)^(m-5)*(m.choose 5 : K)) := by
    have w (i : Fin 6) : z*pivotSeed u i+v=z*(pivotSeed u i+v/z) := by
      rw [mul_add,mul_div_cancel₀ _ g]
    simp only [w,mul_pow,← mul_sum]
    rw [pivot_row r (by omega : m≤80),defect_row b]
    ring
  refine ⟨?_,?_⟩
  · rw [e 5 (by decide),Nat.choose_self,Nat.cast_one,Nat.sub_self,
      pow_zero,mul_one,mul_one]
    exact defect_scale a
  have h : ((Nat.choose 8 5 : ℕ) : K)= -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ,CharP.cast_eq_mod K 3]
    exact Nat.cast_zero
  rw [e 8 (by decide),h,← defect_scale a]
  change -(z^8*(v/z)^3*(-1))= -(-(z^5))*v^3
  field_simp

omit [CharP K 3] in
theorem defect_slope_count [Fintype K] (q : Fintype.card K=81) :
    Fintype.card (DefectSlope K)=16 := by
  obtain ⟨w,h⟩ := orbit_root (K:=K) (b:=16) (by rw [q];decide)
  let f (i : Fin 16) := (w:K)^i.val
  have b : Function.Injective f := by
    intro i j e
    apply Fin.ext
    exact orbit_power_inj w (mem_range.mpr (by rw [h];exact i.isLt))
      (mem_range.mpr (by rw [h];exact j.isLt)) e
  rw [Fintype.card_subtype]
  apply le_antisymm
  · let P := (Polynomial.X^16-1 : Polynomial K)
    have d : P.natDegree=16 := by
      unfold P;rw [← Polynomial.C_1,Polynomial.natDegree_X_pow_sub_C]
    have n : P≠0 := by intro t;rw [t,Polynomial.natDegree_zero] at d;omega
    refine (Polynomial.card_le_degree_of_subset_roots (p:=P) ?_).trans_eq d
    intro z hz
    have e : z^16=1 := (mem_filter.mp hz).2
    rw [Polynomial.mem_roots n,Polynomial.IsRoot]
    simp [P,e]
  have t : (univ.image f).card=16 := by
    rw [card_image_of_injective _ b,card_univ,Fintype.card_fin]
  refine t.symm.trans_le (card_le_card ?_)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,by unfold f;rw [pow_right_comm,orbit_unity h,one_pow]⟩

end FormalResearch.Discrete.Tight.Packed
