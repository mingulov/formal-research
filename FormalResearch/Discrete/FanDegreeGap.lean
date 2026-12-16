import FormalResearch.Discrete.FanDegreeCorners

/-!
# Exactly when the product of individual guarantees is wasteful

The issue is the set of distinct branching degrees, not the
number of components, isolated vertices or degree-one stars.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


def heterogeneous (D : Pattern 2 I E) :=
  ∃ i j, 2 ≤ (children D i).card ∧ (children D i).card < (children D j).card

def separateLoss (D : Pattern 2 I E) :=
  (∏ i, separateFactor (children D i).card)⁻¹

theorem separate_works (g : DisjointStars D) : Universal D (separateLoss D) := by
  apply boundary_sufficient g
  intro q hq
  have n : 0 < ∏ i, separateFactor (children D i).card := prod_pos fun _ _ => separate_pos _
  rw [separateLoss,le_inv_mul_iff₀ n,mul_one]
  exact prod_le_prod (fun _ _ => (separate_pos _).le) (fun _ _ => separate_lower _ hq.1)

theorem one_common_corner (h : ¬heterogeneous D) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, forestBoundary D q = ∏ i, separateFactor (children D i).card := by
  by_cases z : ∃ i, 2 ≤ (children D i).card
  · obtain ⟨i,hi⟩ := z
    obtain ⟨u,v,_⟩ := corner_spec hi
    refine ⟨_,⟨u.le,v.le⟩,prod_congr rfl ?_⟩
    intro j _
    by_cases hj : 2 ≤ (children D j).card
    · have eq : (children D i).card = (children D j).card :=
        le_antisymm (not_lt.mp fun y => h ⟨j,i,hj,y⟩) (not_lt.mp fun y => h ⟨i,j,hi,y⟩)
      simp [boundaryFactor,separateFactor,eq,hj,retained]
    simp [boundaryFactor,separateFactor,hj]
  refine ⟨0,⟨le_rfl,zero_le_one⟩,prod_congr rfl ?_⟩
  intro i _
  simp [boundaryFactor,separateFactor,show ¬2 ≤ (children D i).card from fun y => z ⟨i,y⟩]

theorem forest_saving_iff (g : DisjointStars D) :
    (∃ C : ℝ, Universal D C ∧ C < separateLoss D) ↔ heterogeneous D := by
  constructor
  · rintro ⟨C,c,l⟩
    by_contra v
    obtain ⟨q,hq,e⟩ := one_common_corner v
    have z := (forest_uniform_iff g).mp c q hq
    rw [e] at z
    exact l.not_ge ((inv_le_iff_one_le_mul₀ (prod_pos (fun _ _ => separate_pos _))).mpr z)
  rintro ⟨i,j,hi,t⟩
  obtain ⟨q,hq,_,h⟩ := forest_uniform_exact g
  refine ⟨_,(h _).mpr le_rfl,?_⟩
  have n : 0 < forestBoundary D q := prod_pos fun _ _ => boundary_pos _ hq.1 hq.2
  rw [separateLoss,inv_lt_inv₀ n (prod_pos (fun _ _ => separate_pos _))]
  refine prod_lt_prod (fun _ _ => separate_pos _) (fun _ _ => separate_lower _ hq.1) ?_
  rcases eq_or_ne q (corner (children D i).card) with z|z
  · exact ⟨j,mem_univ _,gap_at_corner (by omega) hq.1 (z ▸ (corner_strict hi t).ne)⟩
  · exact ⟨i,mem_univ _,gap_at_corner hi hq.1 z⟩
end FormalResearch.Discrete.Paths.Fan
