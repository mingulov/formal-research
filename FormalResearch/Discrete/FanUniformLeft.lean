import FormalResearch.Discrete.FanSpread

/-!
# A later degree bound forces a converse

Small uniform loss bounds both the spread of a hub and the
multiplicity of any particular parent set. The two obstructions
together control the number of children of every earlier vertex.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

def copies (A : Pattern 2 I E) (i : I) (U : Finset I) :=
  (children A i).filter (fun j => parents A j = U)

theorem copy_count (k : ℕ) (C : ℝ) :
    ∃ r : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      (∀ j, (parents A j).card ≤ k) → Universal A C →
      ∀ i U, (copies A i U).card ≤ r := by
  obtain ⟨r,g⟩ := eventually_atTop.1 (growth_unbounded.eventually (eventually_gt_atTop (rectFactor k*C)))
  refine ⟨r+1,?_⟩
  intro I E _ _ A z h i U
  by_contra! e
  have n : 2 ≤ (copies A i U).card := by omega
  have v : Repeats A U (copies A i U) := fun j hj => (mem_filter.mp hj).2
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (copies A i U).card)
  have f : i ∈ U := (v _ hj) ▸ (child_iff _ _ _).mp (mem_filter.mp hj).1
  have b : U.card ≤ k := by rw [← v j hj]; exact z j
  exact (g _ (by omega : r ≤ (copies A i U).card)).not_ge
    (repeated_rate h v (card_pos.mpr ⟨i,f⟩) b n)

theorem spread_count (k : ℕ) (C : ℝ) :
    ∃ n : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      (∀ j, (parents A j).card ≤ k) → Universal A C →
      ∀ i, min (children A i).card (vicinity A i).card ≤ n := by
  obtain ⟨a,b⟩ := decay_spec k
  have e : Tendsto (fun n : ℕ => C * (2 * decay k ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ decay k by linarith) b).const_mul 2 |>.const_mul C
  obtain ⟨n,g⟩ := eventually_atTop.1 (e.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨n,?_⟩
  intro I E _ _ A z h i
  exact le_of_not_gt fun u => (g _ u.le).not_ge (hub_control h z i)

theorem count_children (A : Pattern 2 I E) (i : I) (r : ℕ)
    (h : ∀ U, (copies A i U).card ≤ r) :
    (children A i).card ≤ 2^(vicinity A i).card * r := by
  have g : children A i ⊆ (vicinity A i).powerset.biUnion (copies A i) := by
    intro j hj
    exact mem_biUnion.mpr ⟨parents A j,mem_powerset.mpr
      (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩),mem_filter.mpr ⟨hj,rfl⟩⟩
  rw [← card_powerset]
  exact (card_le_card g).trans (card_biUnion_le_card_mul _ _ r (fun U _ => h U))

theorem uniform_left (k : ℕ) (C : ℝ) :
    ∃ m : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      (∀ j, (parents A j).card ≤ k) → Universal A C →
      ∀ i, (children A i).card ≤ m := by
  obtain ⟨r,q⟩ := copy_count k C
  obtain ⟨n,g⟩ := spread_count k C
  refine ⟨max n (2^n*r),?_⟩
  intro I E _ _ A z h i
  rcases min_le_iff.mp (g A z h i) with a|a
  · exact a.trans (le_max_left _ _)
  · exact (count_children A i r (q A z h i)).trans ((Nat.mul_le_mul_right r
      (Nat.pow_le_pow_right (by decide : 0 < 2) a)).trans (le_max_right _ _))

end FormalResearch.Discrete.Paths.Fan
