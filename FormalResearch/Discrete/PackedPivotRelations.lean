import FormalResearch.Discrete.PackedPivotProduct

/-!
# No ternary-valued function avoids all six-point affine orbits in order 81
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {c : ℕ → K} {h d : ℕ}

theorem pivot_relations (q : Fintype.card K=81) (s : PivotSafe c) :
    PivotRelations c := by
  intro h d a p _ u
  let y := h+5*d
  let C (v : K) (m : ℕ) :=
    c m*pivotRow m v * (c (pivotMate y m)*pivotRow (pivotMate y m) v)
  have r : ∑ v : K, v^(80-h)*(∑ m ∈ Icc 1 80, C v m)=0 := by
    unfold C
    simp only [pivot_weighted q s (show y≤160 by unfold y;omega),← Finset.sum_mul]
    rw [pivot_power_sum q (by omega),if_neg (by omega : ¬80∣80-h),zero_mul]
  simp only [mul_sum] at r
  rw [sum_comm] at r
  apply neg_eq_zero.mp
  rw [← sum_neg_distrib]
  refine Eq.trans ?_ r
  apply sum_congr rfl
  intro i hi
  let j := pivotMate y i
  have w (v : K) : v^(80-h)*C v i = (c i*c j)*(v^(80-h)*(pivotRow i v*pivotRow j v)) := by
    unfold C j;ring
  simp only [w,← mul_sum]
  rw [pivot_product q p u hi (show j=pivotMate (h+5*d) i from rfl),mul_neg]

theorem pivot_scalar (q : Fintype.card K=81) {u : Kˣ} (r : orderOf u=5)
    (f : K → K) (p : ∀ x, (f x)^3=f x) :
    ∃ v z : K, z≠0 ∧ ∑ i, f (z*(pivotSeed u i+v))=0 := by
  obtain ⟨c,g⟩ := pivot_expand q f
  have cl := pivot_closed q c (by intro x;rw [g,sub_pow_char,p,p])
  by_contra! bad
  have s : PivotSafe c := by
    intro v z w
    have e := pivot_orbit_sum r c v z
    simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    have a : ((6:ℕ):K)=0 := by rw [CharP.cast_eq_mod K 3];exact Nat.cast_zero
    rw [a,zero_mul,sub_zero] at e
    let A := ∑ i, f (z*(pivotSeed u i+v))
    have b : A^3=A := by unfold A;rw [sum_pow_char];simp only [p]
    have l : A^2=1 := by
      apply mul_right_cancel₀ (show A≠0 from bad v z w)
      rw [← pow_succ,one_mul,b]
    rw [← neg_sq,← e]
    exact l
  exact pivot_contradiction cl (pivot_relations q s) (pivot_at_zero q s)

end FormalResearch.Discrete.Tight.Packed
