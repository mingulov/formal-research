import FormalResearch.Discrete.StarColors

/-!
# A simple graph with static colors

Assign roles using the unordered color set, not the physical positions.
There is no order in the definition of the graph.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

abbrev Dyed (C J : Type) (q : ℕ) := C × J × (Fin q → Duo)

variable [Fintype C] [AddCommGroup C] [Fintype J] {W : Type} [Readout W k J]

def palette (k : ℕ) (S : Finset C) (c : C) : Role k :=
  if h : c ∈ S ∧ Fintype.card ↥S = Fintype.card (Role k) then
    Fintype.equivOfCardEq h.2 ⟨c,h.1⟩
  else core 0

def dye (k : ℕ) (S : Finset C) (v : Dyed C J q) : Vertex k q J :=
  (palette k S v.1,v.2)

def shade (T : Fin q → W) (C : Type) [Fintype C] [AddCommGroup C] :=
  univ.filter (fun S : Finset (Dyed C J q) => S.card = k+3 ∧
    ∑ c ∈ S.image Prod.fst, c = 0 ∧ S.image (dye k (S.image Prod.fst)) ∈ graph T)

theorem shade_uniform (T : Fin q → W) (S : Finset (Dyed C J q)) (h : S ∈ shade T C) :
    S.card = k+3 := (mem_filter.mp h).2.1

def tone (x : Fin r → Dyed C J q) (i : Fin r) : C := (x i).1

def patch (k : ℕ) (x : Fin r → Dyed C J q) : Fin r → Vertex k q J :=
  dye k (univ.image (tone x)) ∘ x

theorem shade_iff (hr : r = k+3) (T : Fin q → W) (x : Fin r → Dyed C J q) :
    x ∈ ordered r (shade T C) ↔ Balanced (tone x) ∧ patch k x ∈ ordered r (graph T) := by
  rw [ordered_view,shade,mem_filter,and_iff_right (mem_univ _),
    image_image,show Prod.fst ∘ x = tone x from rfl, image_image,
    ← ordered_view (x:=dye k (univ.image (tone x)) ∘ x)]
  constructor
  · intro h
    have hi : Function.Injective (tone x) := by
      intro i j e
      exact (roles_bijective hr h.2.2).1
        (congrArg (palette k (univ.image (tone x))) e)
    refine ⟨⟨hi,?_⟩,h.2.2⟩
    have a := h.2.1
    rwa [sum_image hi.injOn] at a
  rintro ⟨⟨hi,z⟩,h⟩
  have xi : Function.Injective x := fun i j he => hi (congrArg Prod.fst he)
  rw [card_image_of_injective _ xi,card_univ,Fintype.card_fin,sum_image hi.injOn]
  exact ⟨hr,z,h⟩

omit [Fintype C] [Fintype J] in
theorem color_roles (hr : r = k+3) {y : Fin r → C} (hy : Balanced y) :
    ∃ loc : Role k ≃ Fin r, ∀ a, palette k (univ.image y) (y (loc a)) = a := by
  have card : Fintype.card (Role k) = r := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  have e : Fintype.card ↥(univ.image y) = Fintype.card (Role k) := by
    rw [Fintype.card_coe,card_image_of_injective _ hy.1,card_univ,Fintype.card_fin,card]
  let g (i : Fin r) := palette k (univ.image y) (y i)
  have inj : Function.Injective g := by
    intro i j eq
    unfold g palette at eq
    rw [dif_pos ⟨mem_image_of_mem y (mem_univ i),e⟩,
      dif_pos ⟨mem_image_of_mem y (mem_univ j),e⟩] at eq
    exact hy.1 (congrArg Subtype.val ((Fintype.equivOfCardEq e).injective eq))
  have b := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,by rw [Fintype.card_fin,card]⟩
  exact ⟨(Equiv.ofBijective g b).symm,(Equiv.ofBijective g b).apply_symm_apply⟩

end FormalResearch.Discrete.Tight.Star
