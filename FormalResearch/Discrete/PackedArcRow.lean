import FormalResearch.Discrete.PackedArcNormal

/-!
# The aggregate over one affine six-return in power coordinates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {m : ℕ} {i t : K}

def arcRow (m : ℕ) (v : K) := ∑ a ∈ Icc 1 728, v^(m-a)*arcPart m a

omit [CharP K 3] in
theorem arc_part_zero (m : ℕ) : (arcPart m 0:K)=0 := by
  simp [arcPart,show arcMoment 0=0 by decide]

theorem arc_row (r : t^3=t+1) (p : i^2= -1) (u : m≤728) (v : K) :
    (∑ j, (sixSeed i t j+v)^m)=arcRow m v := by
  simp only [add_pow]
  rw [sum_comm]
  have b (a : ℕ) (_ : a∈range (m+1)) :
      (∑ j, sixSeed i t j^a*v^(m-a)*(m.choose a : K))=v^(m-a)*arcPart m a := by
    rw [← Finset.sum_mul,← Finset.sum_mul,arc_moment r p,arcPart]
    ring
  rw [sum_congr rfl b,show range (m+1)=insert 0 (Icc 1 m) by ext;simp;omega,
    sum_insert (by simp),arc_part_zero,mul_zero,zero_add]
  refine sum_subset (show Icc 1 m ⊆ Icc 1 728 by intro a; simp;omega) ?_
  intro a ha hb
  have e : m<a := by rw [mem_Icc] at ha hb;omega
  simp [arcPart,Nat.choose_eq_zero_of_lt e]

theorem arc_aggregate (r : t^3=t+1) (p : i^2= -1) (c : ℕ → K) (v z : K) :
    (∑ j, arcPoly c (z*(sixSeed i t j+v)))=arcPoly (fun m => c m*arcRow m v) z := by
  simp only [arcPoly,mul_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [← mul_sum,← mul_sum,arc_row r p (mem_Icc.mp hm).2]
  ring

end FormalResearch.Discrete.Tight.Packed
