import FormalResearch.Discrete.PackedPivotExpand

/-!
# Power moments of the translated fifth-root test
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {u : Kˣ} {m : ℕ}

def pivotSeed (u : Kˣ) := orbitList u 1 5

theorem pivot_seed_moment (r : orderOf u=5) (m : ℕ) :
    ∑ i, pivotSeed u i ^ m = if 0<m ∧ 5∣m then -1 else 0 := by
  by_cases e : m=0
  · subst m
    rw [if_neg (by omega)]
    exact orbit_moments (z:=1) r (l:=2) (by decide) 0 (by decide)
  rw [pivotSeed,orbit_sum _ _ _ (by omega),one_pow,one_mul]
  by_cases d : 5∣m
  · rw [if_pos ⟨by omega,d⟩]
    obtain ⟨a,rfl⟩ := d
    simp only [pow_mul,orbit_unity r,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ,CharP.cast_eq_mod K 3]
    exact Nat.cast_zero
  rw [if_neg (fun h => d h.2)]
  have w : (u:K)^m ≠ 1 := by
    intro b
    have y : u^m = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using b)
    exact d (r ▸ orderOf_dvd_iff_pow_eq_one.mpr y)
  rw [Fin.sum_univ_eq_sum_range (fun i => ((u:K)^m)^i)]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr w)
  rw [geom_sum_mul,pow_right_comm,orbit_unity r,one_pow,sub_self]

def pivotRow (m : ℕ) (v : K) :=
  ∑ a ∈ Icc 1 16, v^(m-5*a) * (m.choose (5*a) : K)

omit [CharP K 3] in
theorem pivot_start (p : m∈Icc 1 80) :
    pivotRow m (0:K) = pivotStart m := by
  have a := mem_Icc.mp p
  by_cases d : m%5=0
  · obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero d
    have b : t∈Icc 1 16 := mem_Icc.mpr (by omega)
    rw [pivotRow,sum_eq_single_of_mem t b]
    · simp [pivotStart,d]
    intro j _ y
    rcases lt_or_gt_of_ne y with g|g
    · rw [zero_pow (by omega : 5*t-5*j≠0),zero_mul]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  rw [pivotStart,if_neg d,pivotRow]
  apply sum_eq_zero
  intro i _
  by_cases h : 5*i≤m
  · rw [zero_pow (by omega : m-5*i≠0),zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

end FormalResearch.Discrete.Tight.Packed
