import FormalResearch.Discrete.FanShapeThreshold

/-!
# The largest branching degree is the only one needed

The forest may have any number of other components, including
isolated vertices and single edges. The criterion has no dependence
on their counts, on the alphabet size or on the priors.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}


def largestBranch (D : Pattern 2 I E) := univ.sup (fun i => (children D i).card)

theorem max_switch (D : Pattern 2 I E) (hd : 2 ≤ largestBranch D) (hp : 0 < P) (pl : P < 1) :
    forestSwitch D P ↔ FullMixed (largestBranch D) P := by
  constructor
  · intro h
    have n : (univ : Finset I).Nonempty := by
      by_contra v
      simp [largestBranch,not_nonempty_iff_eq_empty.mp v] at hd
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup univ n (fun i => (children D i).card)
    change largestBranch D = (children D i).card at e
    rw [e] at hd ⊢
    exact h i hd
  rintro ⟨b,v⟩ i _
  have l : (children D i).card ≤ largestBranch D :=
    le_sup (f:=fun i => (children D i).card) (mem_univ i)
  have a : 0 < (1-P)/P := div_pos (sub_pos.mpr pl) hp
  refine ⟨b,v.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact pow_le_pow_of_le_one
    (sub_nonneg.mpr (pow_le_one₀ a.le b.le)) (sub_le_self _ (sq_nonneg _)) (Nat.sub_le_sub_right l _)

theorem forest_density_switch (g : DisjointStars D) (hd : 2 ≤ largestBranch D) :
    let d := largestBranch D
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ overlapProfile d v = 1 ∧
      (d-1:ℝ)/d < 1/(1+v) ∧ 1/(1+v) < (d:ℝ)/(d+1) ∧
      ∀ P : ℝ, 0 < P → P < 1 → (DeterminedByRows D P ↔ 1/(1+v) ≤ P) := by
  obtain ⟨v,⟨b,l,e⟩,_⟩ := unique_overlap_root hd
  obtain ⟨x,y,t⟩ := overlap_threshold hd b l e
  exact ⟨v,b,l,e,x,y,fun p n h =>
    (forest_determined_iff g n h).trans ((max_switch D hd n h).trans (t p n h))⟩
end FormalResearch.Discrete.Paths.Fan
