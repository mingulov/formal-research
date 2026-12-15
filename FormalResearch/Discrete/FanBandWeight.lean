import FormalResearch.Discrete.FanForestUniversal

/-!
# The total weight of separated scales
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {κ : Type} {S : Finset κ} {x : κ → ℝ} {B : ℕ}

/-- Number of points in any multiplicative interval of ratio two,
including repetitions but not both endpoints. -/
def bandLimit (S : Finset κ) (x : κ → ℝ) (B : ℕ) :=
  ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, x i < 2*x j) → T.card ≤ B

theorem band_descend {M : ℝ} (z : bandLimit S x B)
    (p : ∀ i ∈ S, 0 < x i) (m : 0 ≤ M) (u : ∀ i ∈ S, x i ≤ M) :
    ∑ i ∈ S, x i ≤ 2*B*M := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty]
      positivity
    obtain ⟨i,hi,a⟩ := exists_max_image S x e
    let T := S.filter fun j => x i < 2*x j
    have t : T ⊆ S := filter_subset _ _
    have f := p i hi
    have b := z T t fun j hj k hk => (a j (t hj)).trans_lt (mem_filter.mp hk).2
    have r := ih (S \ T) (sdiff_ssubset t ⟨i,mem_filter.mpr ⟨hi,by linarith⟩⟩)
      (fun A h => z A (h.trans sdiff_subset)) (fun j hj => p j (mem_sdiff.mp hj).1)
      (show 0 ≤ x i / 2 by positivity) (fun j hj => by
        obtain ⟨hj,n⟩ := mem_sdiff.mp hj
        have c := not_lt.mp (fun v => n (mem_filter.mpr ⟨hj,v⟩))
        linarith)
    have g := sum_le_card_nsmul T x (x i) (fun j hj => a j (t hj))
    rw [nsmul_eq_mul] at g
    have h : (T.card:ℝ) ≤ B := by exact_mod_cast b
    rw [← sum_sdiff t]
    linarith only [r,g,mul_le_mul_of_nonneg_right h f.le,
      mul_le_mul_of_nonneg_left (u i hi) (Nat.cast_nonneg B)]

theorem band_weight (z : bandLimit S x B) (p : ∀ i ∈ S, 0 < x i) :
    ∑ i ∈ S, min (x i) (x i)⁻¹ ≤ 4*B := by
  let T := S.filter fun i => x i ≤ 1
  have t : T ⊆ S := filter_subset _ _
  have l := band_descend (S:=T) (x:=x) (B:=B) (fun A h => z A (h.trans t))
    (fun i hi => p i (t hi)) zero_le_one (fun i hi => (mem_filter.mp hi).2)
  have a : bandLimit (S \ T) (fun i => (x i)⁻¹) B := by
    intro A h g
    refine z A (h.trans sdiff_subset) ?_
    intro i hi j hj
    have f := g j hj i hi
    have b := p i (mem_sdiff.mp (h hi)).1
    have c := p j (mem_sdiff.mp (h hj)).1
    field_simp at f
    linarith
  have r := band_descend a (fun i hi => inv_pos.mpr (p i (mem_sdiff.mp hi).1))
    zero_le_one fun i hi => inv_le_one_of_one_le₀
      (le_of_not_ge fun v => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,v⟩))
  rw [← sum_sdiff t]
  refine (add_le_add (sum_le_sum fun i _ => min_le_right (x i) (x i)⁻¹)
    (sum_le_sum fun i _ => min_le_left (x i) (x i)⁻¹)).trans ?_
  linarith only [l,r]

end FormalResearch.Discrete.Paths.Fan
