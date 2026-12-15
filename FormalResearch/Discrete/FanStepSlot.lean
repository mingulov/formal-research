import FormalResearch.Discrete.FanTailRigidity

/-!
# Adding one more leaf: what happens to a cylinder?

Use the larger ambient index set throughout. Replace a previously
inactive letter by the newly drawn letter. Erasing its demand from a
pin costs precisely one factor of the edge density if it was tested.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)}

theorem smaller_star (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) :
    Rectangle (crop D J) {i} J := by
  refine ⟨r.1,g,?_⟩
  intro t
  by_cases h : t ∈ J
  · have u : parents (crop D J) t = parents D t := by
      refine Subset.antisymm (parents_crop _ _ _) ?_
      intro x hx
      obtain ⟨e,he,hx⟩ := mem_row.mp hx
      exact mem_row.mpr ⟨⟨e,he.symm ▸ h⟩,he,hx⟩
    rw [u,r.2.2,if_pos (mem_insert_of_mem h),if_pos h]
  rw [if_neg h]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨e,he,_⟩ := mem_row.mp hx
  exact h ((show D 0 e.val = t from he) ▸ e.property)

def withoutLeaf (j : I) (T : Scope 2 I) := sides (T 1) ((T 0).erase j)

def putLeaf (j : I) (z : Assignment 2 I V) (x : V) : Assignment 2 I V :=
  sides (z 1) (Function.update (z 0) j x)

omit [Fintype I] [Fintype V] in
theorem leaf_pin (j : I) (T : Scope 2 I) (a z : Assignment 2 I V) (x : V) :
    pin T a (putLeaf j z x) ↔
      pin (withoutLeaf j T) a z ∧ (j ∈ T 0 → x = a 0 j) := by
  rw [putLeaf,pin_pair]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨?_,fun h => by simpa using v j h⟩
    intro b
    fin_cases b
    · intro t ht
      obtain ⟨g,f⟩ := mem_erase.mp (show t ∈ (T 0).erase j from ht)
      simpa [Function.update_of_ne g] using v t f
    exact u
  rintro ⟨u,v⟩
  refine ⟨u 1,?_⟩
  intro t ht
  by_cases h : t = j
  · subst t
    simpa using v ht
  rw [Function.update_of_ne h]
  exact u 0 t (mem_erase.mpr ⟨h,ht⟩)

theorem leaf_prior (p : Fin 2 → Law V) (j : I) (T : Scope 2 I) (a : Assignment 2 I V) :
    (Paths.prior p).mass (pin T a) =
      (if j ∈ T 0 then (p 0).p (a 0 j) else 1) *
        (Paths.prior p).mass (pin (withoutLeaf j T) a) := by
  rw [pin_mass,pin_mass,Fin.prod_univ_two,Fin.prod_univ_two]
  change _ = _ * ((∏ x ∈ (T 0).erase j, (p 0).p (a 0 x)) * ∏ x ∈ T 1, (p 1).p (a 1 x))
  split
  next h => rw [← mul_assoc,mul_prod_erase _ (fun x => (p 0).p (a 0 x)) h]
  next h => rw [one_mul,erase_eq_of_notMem h]

omit [Fintype V] in
theorem leaf_path (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (T : Scope 2 I) :
    Paths.price (paths D) T = Paths.price (paths (crop D J)) (withoutLeaf j T) +
      (if j ∈ T 0 then 1 else 0) := by
  have t := smaller_star r g
  rw [Paths.price,Paths.price,Fin.sum_univ_two,Fin.sum_univ_two,rect_right r,rect_left r,
    rect_right t,rect_left t,card_singleton,one_mul,one_mul]
  have e : (withoutLeaf j T 0 ∩ J) = T 0 ∩ J := by
    ext x
    change x ∈ (T 0).erase j ∩ J ↔ _
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact hj h.2,h.1⟩,h.2⟩⟩
  rw [e,show withoutLeaf j T 1 = T 1 by rfl]
  split
  next h =>
    rw [show T 0 ∩ insert j J = insert j (T 0 ∩ J) by ext; simp; grind,
      card_insert_of_notMem (by simp [hj])]
    omega
  next h =>
    rw [show T 0 ∩ insert j J = T 0 ∩ J by ext; simp; grind]
    omega

end FormalResearch.Discrete.Paths.Fan
