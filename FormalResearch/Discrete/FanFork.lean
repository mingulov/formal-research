import FormalResearch.Discrete.FanCharge

/-!
# The intrinsic bipartite obstruction

A fork means one vertex of the earlier part hits two distinct
vertices of the later part. Multiplicity alone is immaterial.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

def parents (A : Pattern 2 I E) (i : I) := neighbors A i 0

def WithoutFork (A : Pattern 2 I E) := ∀ e f, A 1 e = A 1 f → A 0 e = A 0 f

omit [DecidableEq I] in
theorem mem_row {x y : I} :
    x ∈ parents A y ↔ ∃ e, A 0 e = y ∧ A 1 e = x := by
  simp only [parents,neighbors,mem_filter,mem_univ,true_and]
  rfl

omit [DecidableEq I] in
theorem earlier_price (A : Pattern 2 I E) (i : I) :
    paths A 1 i = if ∃ e, A 1 e = i then 1 else 0 := by
  rw [paths_step,show (1:Fin 2) = (0:Fin 1).succ by rfl,push_succ,paths_step,push_zero]
  simp [charge,Paths.price,earlier]

omit [DecidableEq I] in
theorem active_price {x y : I} (h : x ∈ parents A y) : paths A 1 x = 1 := by
  obtain ⟨e,_,v⟩ := mem_row.mp h
  rw [earlier_price,if_pos ⟨e,v⟩]

omit [DecidableEq I] in
theorem later_price (A : Pattern 2 I E) (i : I) :
    paths A 0 i = (parents A i).card := by
  rw [paths_step,push_zero,charge]
  split
  · rename_i h
    obtain ⟨e,he⟩ := h
    have ne : (parents A i).Nonempty := ⟨_,mem_row.mpr ⟨e,he,rfl⟩⟩
    rw [Paths.price,Fin.sum_univ_one]
    have same : paths (earlier A) 0 = paths A 1 := by
      conv_rhs => rw [paths_step,show (1:Fin 2) = (0:Fin 1).succ by rfl,push_succ]
    rw [same]
    change max 1 (∑ u ∈ parents A i, paths A 1 u) = _
    rw [sum_congr rfl (fun u hu => active_price hu),sum_const,nsmul_eq_mul,mul_one]
    exact max_eq_right (card_pos.mpr ne)
  · rename_i h
    symm
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨e,y,_⟩ := mem_row.mp hx
    exact h ⟨e,y⟩

omit [DecidableEq I] in
theorem row_disjoint (h : WithoutFork A) {x y : I} (ne : x ≠ y) :
    Disjoint (parents A x) (parents A y) := by
  apply disjoint_left.mpr
  intro u a b
  obtain ⟨e,p,q⟩ := mem_row.mp a
  obtain ⟨f,r,s⟩ := mem_row.mp b
  exact ne (p.symm.trans ((h e f (q.trans s.symm)).trans r))

theorem fork_obstruction (h : ¬WithoutFork A) :
    ∃ p q : Law Bool, Paths.density (sides p q) binary = 1/2 ∧ ¬ Atomic A (sides p q) binary 1 := by
  unfold WithoutFork at h
  push Not at h
  obtain ⟨e,f,hs,hn⟩ := h
  apply fork_failure (d:=Fintype.card I)
  refine ⟨fun _ => A 1 e,fun z => if z.2 then A 0 e else A 0 f,
    fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    apply Prod.ext (Subsingleton.elim _ _)
    cases a <;> cases b <;> simp_all [Ne.symm hn]
  · intro _ b
    cases b
    · exact ⟨f,hs.symm,rfl⟩
    · exact ⟨e,rfl,rfl⟩
  · intro i
    rw [earlier_price,if_pos ⟨e,rfl⟩]
  · intro j
    rw [later_price]
    exact card_le_univ _

end FormalResearch.Discrete.Paths.Fan
