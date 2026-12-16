import FormalResearch.Discrete.PackedPivotSeed

/-!
# The exact polynomial after summing on an affine orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {u : Kˣ} {m : ℕ}

omit [CharP K 3] in
theorem pivot_residue (b : m≤80) (v : K) :
    ∑ j ∈ range (m+1), (if 0<j ∧ 5∣j then v^(m-j)*(m.choose j : K) else 0) =
      pivotRow m v := by
  rw [← sum_filter]
  let S := (range (80+1)).filter fun j => 0<j ∧ 5∣j
  have p : (range (m+1)).filter (fun j => 0<j ∧ 5∣j) ⊆ S := by
    intro j h
    simp [S] at h ⊢
    omega
  calc
    _ = ∑ j ∈ S, v^(m-j)*(m.choose j : K) := by
      apply sum_subset p
      intro j hj d
      have a : m<j := by simp [S] at hj d;omega
      rw [Nat.choose_eq_zero_of_lt a,Nat.cast_zero,mul_zero]
    _ = _ := by
      unfold pivotRow
      symm
      apply sum_bij (fun a _ => 5*a)
      · intro i hi
        rw [mem_Icc] at hi
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,dvd_mul_right _ _⟩
      · intro a _ b _ e
        omega
      · intro j hj
        obtain ⟨r,x,y⟩ := mem_filter.mp hj
        rw [mem_range] at r
        obtain ⟨a,rfl⟩ := y
        exact ⟨a,mem_Icc.mpr (by omega),rfl⟩
      exact fun _ _ => rfl

theorem pivot_row (r : orderOf u=5) (b : m≤80) (v : K) :
    ∑ i, (pivotSeed u i+v)^m = -pivotRow m v := by
  simp only [add_pow]
  rw [sum_comm,← pivot_residue b v,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,← Finset.sum_mul,pivot_seed_moment r]
  split <;> simp

theorem pivot_orbit_sum (r : orderOf u=5) (c : ℕ → K) (v z : K) :
    ∑ i, pivotPoly c (z*(pivotSeed u i+v)) =
      -pivotPoly (fun m => c m*pivotRow m v) z := by
  simp only [pivotPoly,mul_pow]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,← mul_sum,pivot_row r (mem_Icc.mp hj).2]
  ring

end FormalResearch.Discrete.Tight.Packed
