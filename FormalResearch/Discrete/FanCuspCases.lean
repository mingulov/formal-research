import FormalResearch.Discrete.FanCuspLetters

/-!
# A disjunction on the entire short block
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}

def cuspCold (m : ℕ) (t : Option (Fin m)) : CuspLetter m :=
  match t with
  | none => none
  | some i => some (some i)

omit [Fintype I] [DecidableEq I] in
theorem cusp_choices (s : CuspLetter m) (g : s ≠ none)
    (w : I → CuspLetter m) (h : ∀ k ∈ J, cuspRel m (sides s (w k))) :
    (∃ z, ∀ k ∈ J, w k = some z) ∨
    ∃ t : Fin m, (∃ k ∈ J, w k = some none) ∧
      ∃ k ∈ J, w k = some (some t) := by
  rcases s with _|(_|t)
  · exact (g rfl).elim
  · left
    refine ⟨none,?_⟩
    intro k o
    have r := h k o
    rcases v : w k with _|(_|i) <;> simp [v,cuspRel,sides] at r ⊢
  have d (k) (o : k ∈ J) : w k = some none ∨ w k = some (some t) := by
    have r := h k o
    rcases v : w k with _|(_|i) <;> simp [v,cuspRel,sides] at r ⊢
    exact r.symm
  by_cases f : ∃ k ∈ J, w k = some none
  · by_cases z : ∃ k ∈ J, w k = some (some t)
    · exact .inr ⟨t,f,z⟩
    push Not at z
    exact .inl ⟨none,fun k o => (d k o).resolve_right (z k o)⟩
  push Not at f
  exact .inl ⟨some t,fun k o => (d k o).resolve_left (f k o)⟩

theorem cusp_cases (r : ClusterRows A U W J i j)
    (z : Assignment 2 I (CuspLetter m)) (f : fits A (cuspRel m) z) :
    (∃ t, overlapAll W (fun s => cuspRel m (sides s (cuspCold m t))) z) ∨
    (∃ t, ∀ k ∈ J, z 0 k = some t) ∨
    (∃ t : Fin m, overlapAll U (fun s => s = some (some t)) z) := by
  have h := f
  rw [← scan_parents] at h
  have u : parents A j = W := by rw [r.rows,if_neg r.separate,if_pos rfl]
  have b : overlapAll W (fun s => cuspRel m (sides s (z 0 j))) z :=
    fun k v => h k j (by rwa [u])
  rcases e : z 0 j with _|(_|t)
  · rw [e] at b
    exact .inl ⟨none,b⟩
  swap
  · rw [e] at b
    exact .inl ⟨some t,b⟩
  right
  rw [e] at b
  obtain ⟨x,y⟩ := cluster_shared r
  have v := repeated_valid (cluster_repeats r) _ z f
  rcases cusp_choices (z 1 i) (b i y) (z 0) (fun k o => v k o i x) with q|q
  · exact .inl q
  obtain ⟨t,⟨k,g,l⟩,k',g',l'⟩ := q
  right
  refine ⟨t,?_⟩
  intro w hw
  have m := v k g w hw
  have a := v k' g' w hw
  rw [l] at m
  rw [l'] at a
  exact (show z 1 w = none ∨ z 1 w = some (some t) from a).resolve_left m

end FormalResearch.Discrete.Paths.Fan
