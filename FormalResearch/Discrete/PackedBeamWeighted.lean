import FormalResearch.Discrete.PackedArcCount

/-!
# Weighted Vandermonde on the actual support
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι]
  {x w : ι → K} {r : ℕ}

theorem beam_product (h : ∀ t<r, ∑ i, w i*x i^t=0) (S : Finset ι)
    (j : ℕ) (u : j+S.card<r) :
    ∑ i, w i*x i^j * ∏ a ∈ S, (x i - x a) = 0 := by
  induction S using Finset.induction_on generalizing j with
  | empty => simpa using h j (by simpa using u)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at u
    have p := ih (j+1) (by omega)
    have q := ih j (by omega)
    simp_rw [prod_insert ha]
    have e := sub_eq_zero.mpr (p.trans ((congrArg (x a * ·) q).trans (mul_zero _)).symm)
    rw [mul_sum,← sum_sub_distrib] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro i _
    ring

def beamMass (w : ι → K) := #{i : ι | w i≠0}

theorem beam_strict (f : Function.Injective x)
    (h : ∀ t<r, ∑ i, w i*x i^t=0) (n : ∃ i, w i≠0) : r < beamMass w := by
  obtain ⟨i,p⟩ := n
  let S := univ.filter fun a => w a≠0
  have m : i∈S := mem_filter.mpr ⟨mem_univ _,p⟩
  by_contra! b
  have u : 0+(S.erase i).card<r := by
    rw [card_erase_of_mem m]
    have y := card_pos.mpr ⟨i,m⟩
    change S.card≤r at b
    omega
  have y := beam_product h (S.erase i) 0 u
  rw [sum_eq_single_of_mem i (mem_univ i),pow_zero,mul_one] at y
  · exact (mul_ne_zero p (prod_ne_zero_iff.mpr fun a ha =>
      sub_ne_zero.mpr fun z => (ne_of_mem_erase ha) (f z.symm))) y
  intro a _ e
  by_cases q : w a=0
  · rw [q,zero_mul,zero_mul]
  have j : a∈S.erase i := mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,q⟩⟩
  rw [prod_eq_zero j (sub_self _),mul_zero]

end FormalResearch.Discrete.Tight.Packed
