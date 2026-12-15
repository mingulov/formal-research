import FormalResearch.Discrete.StarClash

/-!
# Price of one collision in an arbitrary bounded-degree graph

Disjoint arcs cost two independent equalities. Overlapping distinct
arcs cost at least one, and there are few of these.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {U J A : Type} [DecidableEq U] [DecidableEq A]


variable [Fintype U] (J : Type) [Fintype J] [Nonempty J]

theorem overlap_price {e f : Arc U} (ne : e ≠ f) :
    (uniform (U → J)).mass (repeatAt (e,f)) ≤ (Fintype.card J:ℝ)⁻¹ := by
  by_cases a : e.1 = f.1
  · have b : e.2 ≠ f.2 := fun g => ne (Prod.ext a g)
    rw [← shadow_coincide (V:=J) e.2 f.2 b]
    exact Law.mass_le _ fun x h => congrArg Prod.snd h
  rw [← shadow_coincide (V:=J) e.1 f.1 a]
  exact Law.mass_le _ fun x h => congrArg Prod.fst h

theorem separate_price {e f : Arc U} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (h : Disjoint (endpoints e) (endpoints f)) :
    (uniform (U → J)).mass (repeatAt (e,f)) ≤ ((Fintype.card J:ℝ)⁻¹)^2 := by
  have ne (i j : U) (hi : i ∈ endpoints e) (hj : j ∈ endpoints f) : i ≠ j := by
    intro eq
    exact disjoint_left.mp h hi (eq.symm ▸ hj)
  have a : e.1 ≠ f.1 := ne _ _ (by simp [endpoints]) (by simp [endpoints])
  have b : e.2 ≠ f.2 := ne _ _ (by simp [endpoints]) (by simp [endpoints])
  have a' : e.2 ≠ f.1 := ne _ _ (by simp [endpoints]) (by simp [endpoints])
  have b' : f.2 ≠ e.1 := Ne.symm (ne _ _ (by simp [endpoints]) (by simp [endpoints]))
  let S : Finset U := {e.1,f.1}
  let P (x : U → J) := x e.1 = x f.1
  let Q (x : U → J) := x e.2 = x f.2
  have hp : Reads S P := by
    intro x y g
    simp only [P,g e.1 (by simp [S]),g f.1 (by simp [S])]
  have hq : ∀ x y, (∀ i ∉ S, x i = y i) → (Q x ↔ Q y) := by
    intro x y g
    simp only [Q,g e.2 (by simp [S,Ne.symm he,a']),g f.2 (by simp [S,Ne.symm hf,b'])]
  refine (Law.mass_le _ (B:=fun x => P x ∧ Q x) (fun x c =>
    ⟨congrArg Prod.fst c,congrArg Prod.snd c⟩)).trans_eq ?_
  rw [split_test S hp hq,pow_two]
  exact congrArg₂ (· * ·) (shadow_coincide _ _ a) (shadow_coincide _ _ b)

theorem conflict_price (E : Finset (Arc U)) (D : ℕ)
    (degree : ∀ i, (incident E i).card ≤ D) (loop : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ a ∈ conflicts E, (uniform (U → J)).mass (repeatAt a)) ≤
      E.card * (2*(D:ℝ)*(Fintype.card J:ℝ)⁻¹ + E.card*((Fintype.card J:ℝ)⁻¹)^2) := by
  let R (e : Arc U) := incident E e.1 ∪ incident E e.2
  let h := (Fintype.card J:ℝ)⁻¹
  rw [conflicts,sum_filter,sum_product,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro e he
  refine le_trans (sum_le_sum (g:=fun f => (if f ∈ R e then h else 0)+h^2) ?_) ?_
  · intro f hf
    by_cases ne : e = f
    · simp [ne,h]
      split <;> positivity
    rw [if_pos ne]
    by_cases g : f ∈ R e
    · rw [if_pos g]
      exact (overlap_price J ne).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [if_neg g,zero_add]
    refine separate_price J (loop _ he) (loop _ hf) ?_
    apply disjoint_left.mpr
    intro i hi gi
    have e' : f ∈ incident E i := mem_filter.mpr ⟨hf,gi⟩
    simp only [endpoints,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact g (mem_union_left _ e')
    exact g (mem_union_right _ e')
  rw [sum_add_distrib,sum_ite_mem E (R e) (fun _ => h),sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have size := (card_le_card (inter_subset_right (s₁:=E) (s₂:=R e))).trans
    ((card_union_le _ _).trans (Nat.add_le_add (degree _) (degree _)))
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show (E ∩ R e).card ≤ 2*D by omega)) (by unfold h; positivity)) le_rfl

end FormalResearch.Discrete.Tight.Star
