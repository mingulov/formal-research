import FormalResearch.Discrete.ClockHost

/-!
# An edge-density lower bound valid for every table

Use only one ordering of the roles. Choose all IDs and every phase
pair except at a distinguished role. The missing pair is then forced
in every copy. The discarded orderings cost a constant independent
of the copy count and the ID alphabet size.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r m q : ℕ} {J : Type} [Fintype J] {T : Repeats q k J}

def completePhase (j : Fin r) (g : Outside j → Duo) (target : Duo) (i : Fin r) :=
  if h : i = j then target - ∑ a, g a else g ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩

theorem complete_off (j : Fin r) (g : Outside j → Duo) (target : Duo) (i : Outside j) :
    completePhase j g target i.val = g i := by
  rw [completePhase,dif_neg (mem_erase.mp i.property).1]

theorem complete_sum (j : Fin r) (g : Outside j → Duo) (target : Duo) :
    ∑ i, completePhase j g target i = target := by
  rw [← sum_erase_add _ _ (mem_univ j),sum_subtype (p:=fun i => i ∈ univ.erase j)
    (univ.erase j) (fun _ => Iff.rfl)]
  simp_rw [complete_off]
  rw [completePhase,dif_pos rfl]
  abel

def makeEdge (loc : Role k ≃ Fin r) (T : Repeats q k J)
    (a : (Fin r → J) × (Fin q → Outside (loc (core 0)) → Duo))
    (i : Fin r) : Vertex k q J :=
  (loc.symm i,a.1 i,fun t => completePhase (loc (core 0)) (a.2 t)
    (response (T t).1 (T t).2 (fun x => a.1 (loc x))) i)

theorem made_edge (loc : Role k ≃ Fin r) (T : Repeats q k J) (a) :
    makeEdge loc T a ∈ ordered r (graph T) := by
  rw [ordered_view,graph_iff]
  let x := makeEdge loc T a
  refine ⟨x ∘ loc,?_,?_,?_⟩
  · rw [← image_image,image_univ_of_surjective loc.surjective]
  · intro j
    exact loc.symm_apply_apply j
  intro t
  change (∑ j, (x (loc j)).2.2 t) = _
  rw [loc.sum_comp (fun j => (x j).2.2 t)]
  exact complete_sum _ _ _

omit [Fintype J] in
theorem makeEdge_injective (loc : Role k ≃ Fin r) (T : Repeats q k J) :
    Function.Injective (makeEdge loc T) := by
  intro a b h
  refine Prod.ext (funext fun i => congrArg (fun x => x.2.1) (congrFun h i)) ?_
  funext t i
  have v := congrArg (fun x => x.2.2 t) (congrFun h i.val)
  simpa only [makeEdge,complete_off] using v

theorem edge_count (loc : Role k ≃ Fin r) (T : Repeats q k J) :
    Fintype.card J ^ r * (9^(r-1))^q ≤ (ordered r (graph T)).card := by
  let f : (Fin r → J) × (Fin q → Outside (loc (core 0)) → Duo) → ↥(ordered r (graph T)) :=
    fun a => ⟨_,made_edge loc T a⟩
  have v := Fintype.card_le_of_injective f (fun a b e =>
    makeEdge_injective loc T (congrArg Subtype.val e))
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Fintype.card_fin,d,Fintype.card_coe] at v
  exact v

theorem vertex_size (loc : Role k ≃ Fin r) (q : ℕ) :
    Fintype.card (Vertex k q J) = r*(Fintype.card J*9^q) := by
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_congr loc,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,d]

theorem edge_density [Nonempty J] (loc : Role k ≃ Fin r) (T : Repeats q k J) :
    1 / ((r:ℝ)^r * 9^q) ≤
      ((ordered r (graph T)).card:ℝ) / (Fintype.card (Vertex k q J):ℝ)^r := by
  have hr : 1 ≤ r := by rw [role_size loc]; omega
  rw [vertex_size loc]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (edge_count loc T)) (by positivity))
  push_cast
  have e : ((9:ℝ)^q)^r = 9^q*(9^(r-1))^q := by
    rw [← pow_mul,Nat.mul_comm, pow_mul,
      show (9:ℝ)^r = 9*9^(r-1) by rw [← pow_succ',Nat.sub_add_cancel hr],mul_pow]
  rw [mul_pow,mul_pow,e]
  exact le_of_eq (by field_simp)

end FormalResearch.Discrete.Tight
