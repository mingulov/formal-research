import FormalResearch.Discrete.FanClusterClip

/-!
# Deleting unpinned columns with the normalizer held fixed
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {H B N M ε : ℝ} {f : (I → V) → V → ℝ}

/-- Deleting the unpinned columns from a normalized ray is exact. -/
theorem cluster_delete {g : V → ℝ} (a : 0 < (p 0).av g)
    (J : Finset I) (T : Scope 2 I) (z : Assignment 2 I V) :
    (block (brushPinned p T z 0)).av (overlapRay J (p 0) g) =
      overlapRay (J ∩ T 0) (p 0) g (z 0) := by
  let S := J ∩ T 0
  have e : S ⊆ J := inter_subset_left
  have m : (∏ i ∈ J \ S, (brushPinned p T z 0 i).av g) =
      (p 0).av g ^ (J \ S).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    simp [brushPinned,show i ∉ T 0 from fun w => v (mem_inter.mpr ⟨u,w⟩)]
  have v : (∏ i ∈ S, (brushPinned p T z 0 i).av g) = overlapProd S g (z 0) := by
    apply prod_congr rfl
    intro i hi
    rw [brushPinned,if_pos (mem_inter.mp hi).2,brush_eval]
  unfold overlapRay
  simp only [div_eq_inv_mul,Law.av_scale,overlap_prod_avg]
  rw [← prod_sdiff e,m,v,← card_sdiff_add_card_eq_card e,pow_add]
  change _ = ((p 0).av g ^ S.card)⁻¹ * overlapProd S g (z 0)
  field_simp

theorem cluster_tilt_reduce (n : ∀ x y, 0 ≤ f x y) (h : 0 < H)
    (x : I → V) (T : Scope 2 I) (z : Assignment 2 I V) :
    (block (brushPinned p T z 0)).av (clusterTilt p J H f x) =
      clusterLoad p J H f x * overlapRay (J ∩ T 0) (p 0) (f x) (z 0) := by
  unfold clusterTilt
  rw [Law.av_scale]
  by_cases a : 0 < (p 0).av (f x)
  · rw [cluster_delete a]
  rw [cluster_load_zero n h x a,zero_mul,zero_mul]

theorem cluster_tilt_free (n : ∀ x y, 0 ≤ f x y) (h : 0 < H)
    (T : Scope 2 I) (z : Assignment 2 I V) (e : J ∩ T 0 = ∅) :
    clusterAvg (brushPinned p T z) (clusterTilt p J H f) ≤
      (block (brushPinned p T z 1)).av (fun x => (p 0).av (f x)) := by
  apply Law.av_le
  intro x
  rw [cluster_tilt_reduce n h,e]
  simpa only [overlapRay,overlapProd,prod_empty,card_empty,pow_zero,div_one,mul_one]
    using (cluster_load_le (p:=p) (J:=J) (f:=f) h x)

end FormalResearch.Discrete.Paths.Fan
