import FormalResearch.Discrete.FanOverlapDecay

/-!
# Necessary overlap scales in arbitrary components
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- No restriction on other rows, on edge repetitions or on how the
witnessing law correlates different coordinates. -/
theorem overlap_lower (h : Universal A C)
    (g : 1 ≤ (parents A i ∩ parents A j).card) (n : 0 < m)
    (l : m ≤ 1/16) (c : C*m ≤ 1/8) :
    overlapGauge m (2*C/m^3) (parents A i ∩ parents A j).card
      (parents A i).card (parents A j).card := by
  obtain ⟨x,Q,u,v,w,e⟩ := overlap_root g n (by linarith)
  obtain ⟨k,q,y⟩ := overlap_pivot u v e
  have p : 0 < Q := by linarith only [k]
  obtain ⟨L,H,β,a,b,d,r,s,o,z,t,f,jj⟩ :=
    overlap_letters g u v e w l (parents A i).card
  have y₁ := overlap_test h i j p a b d r s o
  have pc := universal_ge h
  rw [z,f] at y₁
  rw [f] at jj
  have y₂ := mul_le_mul_of_nonneg_left t (zero_le_one.trans pc)
  refine ⟨x,Q,u,v,w,e,overlap_load g (card_le_card inter_subset_left) pc n c p q.le
    (w ▸ pow_le_pow_left₀ u.le y _) jj ?_⟩
  linarith only [y₁,y₂]

def overlapMargin (C : ℝ) := 1/(16*max 1 C)
def overlapScale (C : ℝ) := max 1 (2*C/(overlapMargin C)^3)

theorem overlap_margin (C : ℝ) : 0 < overlapMargin C ∧ overlapMargin C ≤ 1/16 ∧
    C*overlapMargin C ≤ 1/8 ∧ 1 ≤ overlapScale C := by
  have n : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  unfold overlapMargin
  refine ⟨by positivity,?_,?_,le_max_left _ _⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith only [le_max_left (1:ℝ) C]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [le_max_right (1:ℝ) C,n]

theorem overlap_necessary (h : Universal A C)
    (g : 1 ≤ (parents A i ∩ parents A j).card) :
    overlapGauge (overlapMargin C) (overlapScale C) (parents A i ∩ parents A j).card
      (parents A i).card (parents A j).card := by
  obtain ⟨n,l,c,_⟩ := overlap_margin C
  obtain ⟨x,Q,u,v,w,e,z⟩ := overlap_lower h g n l c
  exact ⟨x,Q,u,v,w,e,z.trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Nat.cast_nonneg _))⟩

end FormalResearch.Discrete.Paths.Fan
