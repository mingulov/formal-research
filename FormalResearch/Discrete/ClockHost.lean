import FormalResearch.Discrete.ClockCopies
import FormalResearch.Discrete.TightUniform

/-!
# An ordinary simple hypergraph for each fixed choice of tables

A vertex has a role, an ID, and a pair of phases in each copy.
No randomness is needed for the definition of its edge set.
The witness enumerating an edge by roles is unique.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Vertex (k q : ℕ) (J : Type) := Role k × J × (Fin q → Duo)

variable {k r m q : ℕ} {J : Type} [Fintype J] {T : Repeats q k J}

def EdgeRule (T : Repeats q k J) (S : Finset (Vertex k q J)) : Prop :=
  ∃ x : Role k → Vertex k q J,
    univ.image x = S ∧ (∀ a, (x a).1 = a) ∧
    ∀ t, ∑ a, (x a).2.2 t = response (T t).1 (T t).2 (fun a => (x a).2.1)

def graph (T : Repeats q k J) := univ.filter (EdgeRule T)

theorem graph_iff {S : Finset (Vertex k q J)} : S ∈ graph T ↔ EdgeRule T S :=
  by simp [graph]

theorem graph_uniform (T : Repeats q k J) (S : Finset (Vertex k q J)) (h : S ∈ graph T) :
    S.card = k+3 := by
  obtain ⟨x,rfl,hx,_⟩ := graph_iff.mp h
  have inj : Function.Injective x := fun a b e =>
    (hx a).symm.trans ((congrArg Prod.fst e).trans (hx b))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

theorem ordered_view_classical {V : Type} [Fintype V]
    {G : Finset (Finset V)} {x : Fin r → V} :
    x ∈ ordered r G ↔ univ.image x ∈ G := by simp [ordered]

theorem ordered_view {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {x : Fin r → V} :
    x ∈ ordered r G ↔ univ.image x ∈ G := by
  rw [ordered_view_classical]
  have e : (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V) :=
    Subsingleton.elim _ _
  rw [e]

theorem roles_bijective (hr : r = k+3) {x : Fin r → Vertex k q J}
    (h : x ∈ ordered r (graph T)) : Function.Bijective (fun j => (x j).1) := by
  obtain ⟨f,e,hf,_⟩ := graph_iff.mp (ordered_view.mp h)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega⟩
  intro a
  obtain ⟨j,_,hj⟩ := mem_image.mp (show f a ∈ univ.image x by
    rw [← e]; exact mem_image_of_mem f (mem_univ _))
  exact ⟨j,(congrArg Prod.fst hj).trans (hf a)⟩

theorem edge_response (loc : Role k ≃ Fin r) {x : Fin r → Vertex k q J}
    (h : x ∈ ordered r (graph T)) (roles : ∀ a, (x (loc a)).1 = a) (t : Fin q) :
    ∑ j, (x j).2.2 t = response (T t).1 (T t).2 (fun a => (x (loc a)).2.1) := by
  obtain ⟨f,e,hf,hy⟩ := graph_iff.mp (ordered_view.mp h)
  have eq (a : Role k) : x (loc a) = f a := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (show x (loc a) ∈ univ.image f by
      rw [e]; exact mem_image_of_mem x (mem_univ _))
    have v : b = a := (hf b).symm.trans ((congrArg Prod.fst hb).trans (roles a))
    exact hb.symm.trans (congrArg f v)
  rw [← loc.sum_comp (fun j => (x j).2.2 t)]
  simp_rw [eq]
  exact hy t

theorem roles_stable {X Y : Fin r → Vertex k q J} (hr : r = k+3)
    (h : ∀ d ≤ r, mixedWord X Y d ∈ ordered r (graph T)) (j : Fin r) :
    (X j).1 = (Y j).1 := by
  have a := roles_bijective hr (h j.val j.isLt.le)
  have b := roles_bijective hr (h _ j.isLt)
  obtain ⟨d,v⟩ := b.2 (X j).1
  by_cases e : d = j
  · simpa [e,mixedWord] using v.symm
  have ne : d.val ≠ j.val := fun u => e (Fin.ext u)
  have v' : (mixedWord X Y j.val d).1 = (mixedWord X Y j.val j).1 := by
    simpa [mixedWord,show d.val < j.val+1 ↔ d.val < j.val by omega] using v
  exact False.elim (e (a.1 v'))

theorem ordered_all {x : Fin (m+2) → Fin r → Vertex k q J} (hr : r = k+3)
    (h : Windows (ordered r (graph T)) m x) (i : Fin (m+2)) (d : ℕ) (hd : d ≤ r) :
    mixedWord (x i) (x (i+1)) d ∈ ordered r (graph T) := by
  rcases hd.eq_or_lt with e|e
  · subst d
    have eq : mixedWord (x i) (x (i+1)) r = x (i+1) := funext fun j => by
      simp [mixedWord,j.isLt]
    rw [eq]
    exact h.member (by omega) _
  exact h i ⟨d,e⟩

theorem fixed_roles {x : Fin (m+2) → Fin r → Vertex k q J} (hr : r = k+3)
    (h : Windows (ordered r (graph T)) m x) :
    ∃ loc : Role k ≃ Fin r, ∀ i a, (x i (loc a)).1 = a := by
  let e := Equiv.ofBijective (fun j => (x 0 j).1)
    (roles_bijective hr (h.member (by omega) 0))
  refine ⟨e.symm,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => exact fun a => e.apply_symm_apply a
  | succ i ih =>
    intro a
    have v : i.castSucc + 1 = i.succ := Fin.ext
      (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
    rw [← v,← roles_stable hr (ordered_all hr h i.castSucc)]
    exact ih a

end FormalResearch.Discrete.Tight
