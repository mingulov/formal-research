import FormalResearch.Discrete.FanRate

/-!
# The complete bipartite case

All active later vertices have exactly the same earlier parent set.
Neither side has to have bounded degree. Isolates remain permitted.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def Rectangle (A : Pattern 2 I E) (U J : Finset I) :=
  U.Nonempty ∧ J.Nonempty ∧ ∀ j, parents A j = if j ∈ J then U else ∅

variable {A : Pattern 2 I E} {U J : Finset I}

theorem rect_source (h : Rectangle A U J) : sources (parents A) = U := by
  ext i
  obtain ⟨j,hj⟩ := h.2.1
  constructor
  · intro v
    obtain ⟨u,_,e⟩ := mem_biUnion.mp v
    rw [h.2.2] at e
    split at e
    · exact e
    · simp at e
  · intro v
    exact mem_biUnion.mpr ⟨j,mem_univ _,by rwa [h.2.2,if_pos hj]⟩

theorem rect_left (h : Rectangle A U J) (s : Finset I) :
    (∑ i ∈ s, paths A 1 i) = (s ∩ U).card := by
  simp only [earlier_cost,rect_source h,← sum_filter]
  rw [show s.filter (fun i => i ∈ U) = s ∩ U by ext; simp]
  simp

theorem rect_right (h : Rectangle A U J) (s : Finset I) :
    (∑ i ∈ s, paths A 0 i) = U.card * (s ∩ J).card := by
  have g (i : I) : paths A 0 i = if i ∈ J then U.card else 0 := by
    rw [later_price,h.2.2]
    split <;> simp
  simp only [g,← sum_filter]
  rw [show s.filter (fun i => i ∈ J) = s ∩ J by ext; simp]
  simp [Nat.mul_comm]

def iid (I : Type) [Fintype I] [DecidableEq I] (p : Law V) := block (fun _ : I => p)

def volume (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) (x : I → V) :=
  (p 0).mass (common R U x)

def level (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :=
  (iid I (p 1)).av (volume p R U)

omit [Fintype I] [DecidableEq I] in
theorem volume_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U : Finset I) (x : I → V) : 0 ≤ volume p R U x := Law.mass_nonneg _ _

theorem common_slice (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U : Finset I) (y : V) :
    (iid I (p 1)).mass (fun x => common R U x y) = (column p R y)^U.card := by
  let f (i : I) (z : V) := i ∈ U → hit R y z
  refine (block_mass (fun _ : I => p 1) f).trans ?_
  rw [← prod_subset (subset_univ U) (f:=fun i => (p 1).mass (f i)) ?_,← prod_const]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies]
    rfl
  · intro i _ h
    simp [f,h,Law.mass,Law.av_const]

theorem level_eq (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :
    level p R U = moment (p 0) (column p R) U.card := by
  unfold level volume
  rw [mass_flip _ _ (common R U)]
  exact Law.av_congr _ fun y _ => common_slice _ _ _ _

theorem level_ge (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : Finset I) :
    Paths.density p R ^ U.card ≤ level p R U := by
  have g := moment_gap (p 0) (q:=column p R) (fun _ => Law.mass_nonneg _ _) 0 U.card
  rw [level_eq]
  rw [column_mean] at g
  simpa [moment,Law.av_const] using g

end FormalResearch.Discrete.Paths.Fan
