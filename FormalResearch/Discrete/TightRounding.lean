import FormalResearch.Discrete.TightEntropy

/-!
# Shared-denominator approximants for arbitrary finite laws

One distinguished atom receives all leftover mass. Its probability
also converges by normalization. Zero weights cause no division by
zero because the denominator is the common sample size, not a weight.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset Filter Topology
open scoped Classical

variable {V : Type} [Fintype V]

def Law.down (p : Law V) (n : ℕ) (x : V) := ⌊((n+1:ℕ):ℝ) * p.p x⌋₊

def Law.multiple (p : Law V) (z : V) (n : ℕ) (x : V) :=
  p.down n x + if x = z then n+1 - ∑ y, p.down n y else 0

theorem Law.down_sum (p : Law V) (n : ℕ) : (∑ x, p.down n x) ≤ n+1 := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_sum]
  have h : ∀ x, (p.down n x : ℝ) ≤ ((n+1:ℕ):ℝ)*p.p x :=
    fun x => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nn x))
  exact (sum_le_sum (s:=univ) (fun x _ => h x)).trans_eq (by rw [← mul_sum,p.total,mul_one])

theorem Law.multiple_sum (p : Law V) (z : V) (n : ℕ) : (∑ x, p.multiple z n x) = n+1 := by
  unfold multiple
  rw [sum_add_distrib,Fintype.sum_ite_eq']
  exact Nat.add_sub_of_le (p.down_sum n)

theorem Law.down_limit (p : Law V) (x : V) :
    Tendsto (fun n => (p.down n x : ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 (p.p x)) := by
  have large : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have lower : Tendsto (fun n : ℕ => p.p x - ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 (p.p x)) := by
    simpa only [sub_zero,Pi.inv_apply] using (tendsto_const_nhds (x:=p.p x)).sub large.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
  · intro n
    change p.p x - ((n+1:ℕ):ℝ)⁻¹ ≤ (p.down n x : ℝ)/((n+1:ℕ):ℝ)
    have h : 0 < ((n+1:ℕ):ℝ) := by positivity
    rw [le_div_iff₀ h,sub_mul,inv_mul_cancel₀ h.ne']
    have hh : ((n+1:ℕ):ℝ)*p.p x < (p.down n x:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  intro n
  exact (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).mpr
    ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nn x))).trans_eq (mul_comm _ _))

theorem Law.multiple_limit (p : Law V) (z x : V) :
    Tendsto (fun n => (p.multiple z n x : ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 (p.p x)) := by
  by_cases e : x = z
  · have s : Tendsto (fun n => ∑ y, (p.down n y:ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 1) := by
      simpa only [p.total] using tendsto_finsetSum univ (fun y _ => p.down_limit y)
    have a := (p.down_limit x).add ((tendsto_const_nhds (x:=(1:ℝ))).sub s)
    rw [sub_self,add_zero] at a
    apply a.congr'
    exact Eventually.of_forall fun n => by
      simp only [multiple,e,↓reduceIte,Nat.cast_add (p.down n z) _,
        Nat.cast_sub (p.down_sum n),Nat.cast_sum,add_div,sub_div,
        div_self (by positivity : ((n+1:ℕ):ℝ) ≠ 0),sum_div]
  simpa only [multiple,if_neg e,add_zero] using p.down_limit x

def Law.slots (p : Law V) (z : V) (n : ℕ) :
    Fin (n+1) ≃ Σ x, Fin (p.multiple z n x) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,p.multiple_sum])

def Law.draw (p : Law V) (z : V) (n : ℕ) (i : Fin (n+1)) := (p.slots z n i).1

theorem Law.draw_limit (p : Law V) (z x : V) :
    Tendsto (fun n => ((uniform (Fin (n+1))).map (p.draw z n)).p x) atTop (𝓝 (p.p x)) := by
  apply (p.multiple_limit z x).congr'
  exact Eventually.of_forall fun n => by
    have e := (p.slots z n).sum_comp (fun a =>
      if a.1 = x then ((n+1:ℕ):ℝ)⁻¹ else 0)
    rw [Fintype.sum_sigma] at e
    simpa [map,uniform,draw,div_eq_mul_inv] using e.symm

end FormalResearch.Discrete.Tight
