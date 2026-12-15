import FormalResearch.Discrete.StarShade

/-!
# Counting the color-host edges

One free phase completion for every ordered balanced color tuple.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable [Fintype C] [AddCommGroup C] [Fintype J] {W : Type} [Readout W k J]

def place (hr : r = k+3) (y : {y : Fin r → C // Balanced y}) :=
  Classical.choose (color_roles hr y.property)

abbrev MakeData (c : Fin r) (C J : Type) [AddCommGroup C] (q : ℕ) :=
  {y : Fin r → C // Balanced y} × (Fin r → J) × (Fin q → Outside c → Duo)

def coloredEdge (hr : r = k+3) (c : Fin r) (T : Fin q → W) (a : MakeData c C J q)
    (i : Fin r) : Dyed C J q :=
  (a.1.val i,a.2.1 i,fun t => completePhase c (a.2.2 t)
    (Readout.read (T t) (fun x => a.2.1 (place hr a.1 x))) i)

theorem colored_member (hr : r = k+3) (c : Fin r) (T : Fin q → W) (a : MakeData c C J q) :
    coloredEdge hr c T a ∈ ordered r (shade T C) := by
  let loc := place hr a.1
  let x := patch k (coloredEdge hr c T a)
  rw [shade_iff hr]
  refine ⟨a.1.property,?_⟩
  rw [ordered_view,graph_iff]
  refine ⟨x ∘ loc,?_,?_,?_⟩
  · rw [← image_image,image_univ_of_surjective loc.surjective]
  · exact Classical.choose_spec (color_roles hr a.1.property)
  intro t
  change (∑ j, (x (loc j)).2.2 t) = _
  rw [loc.sum_comp (fun j => (x j).2.2 t)]
  exact complete_sum _ _ _

omit [Fintype C] [Fintype J] in
theorem colored_inj (hr : r = k+3) (c : Fin r) (T : Fin q → W) :
    Function.Injective (coloredEdge (C:=C) hr c T) := by
  intro a b h
  refine Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (congrFun h i))) ?_
  refine Prod.ext (funext fun i => congrArg (fun x => x.2.1) (congrFun h i)) ?_
  funext t i
  have v := congrArg (fun x => x.2.2 t) (congrFun h i.val)
  simpa only [coloredEdge,complete_off] using v

theorem colored_count (hr : r = k+3) (T : Fin q → W) :
    Fintype.card {x : Fin r → C // Balanced x} *
      (Fintype.card J ^ r * (9^(r-1))^q) ≤ (ordered r (shade T C)).card := by
  let c : Fin r := ⟨0,by omega⟩
  let g : MakeData c C J q → ↥(ordered r (shade T C)) := fun a => ⟨_,colored_member hr c T a⟩
  have v := Fintype.card_le_of_injective g (fun a b e =>
    colored_inj hr c T (congrArg Subtype.val e))
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α:=Fin r),
    Fintype.card_fun (α:=Fin q),Fintype.card_fun (α:=Outside c),
    Fintype.card_coe (s:=univ.erase c),card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Fintype.card_fin,d,Fintype.card_coe (s:=ordered r (shade T C))] at v
  exact v

omit [AddCommGroup C] in
theorem shade_order (C J : Type) [Fintype C] [Fintype J] (q : ℕ) :
    Fintype.card (Dyed C J q) = Fintype.card C*(Fintype.card J*9^q) := by
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,d]

theorem shade_density [Nonempty J] (hr : r = k+3) (T : Fin q → W) :
    (1-(r:ℝ)*r/Fintype.card C)/(Fintype.card C * (9:ℝ)^q) ≤ edgeD r (shade T C) := by
  have hr' : 3 ≤ r := by omega
  have one : 1 ≤ r := by omega
  have hg (S) (hs : S ∈ shade T C) : S.card = r := (shade_uniform T S hs).trans hr.symm
  rw [edgeD,← ordered_card hg,shade_order]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (colored_count hr T)) (by positivity))
  push_cast
  have e : ((9:ℝ)^q)^r = 9^q*(9^(r-1))^q := by
    rw [← pow_mul,Nat.mul_comm, pow_mul,
      show (9:ℝ)^r = 9*9^(r-1) by rw [← pow_succ',Nat.sub_add_cancel one],mul_pow]
  rw [show (1-(r:ℝ)*r/Fintype.card C)/(Fintype.card C * (9:ℝ)^q) =
    (1-(r:ℝ)*r/Fintype.card C)/Fintype.card C/9^q by field_simp]
  refine (div_le_div_of_nonneg_right (color_rate hr' C) (by positivity : 0 ≤ (9:ℝ)^q)).trans_eq ?_
  rw [mul_pow,mul_pow,e]
  field_simp

end FormalResearch.Discrete.Tight.Star
