import FormalResearch.Discrete.StarDemands

/-!
# The ordinary shadow-chart host

A vertex is an ID and a vector of phase pairs. All role charts and
rule tables are fixed when the graph is formed.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


abbrev Token (q : ℕ) (J : Type) := J × (Fin q → Duo)

variable {W : Type} [Readout W k J] {T : Fin q → W} {σ : Atlas k J}

def Realizes (σ : Atlas k J) (T : Fin q → W) (x : Role k → Token q J) :=
  Mapped σ (Prod.fst ∘ x) ∧
  ∀ t, ∑ a, (x a).2 t = Readout.read (T t) (Prod.fst ∘ x)

variable [Fintype J]

def sheet (σ : Atlas k J) (T : Fin q → W) :=
  univ.filter (fun S : Finset (Token q J) =>
    ∃ x : Role k → Token q J, univ.image x = S ∧ Realizes σ T x)

theorem sheet_uniform (σ : Atlas k J) (T : Fin q → W)
    (S : Finset (Token q J)) (h : S ∈ sheet σ T) : S.card = k+3 := by
  obtain ⟨_,x,rfl,hx⟩ := mem_filter.mp h
  have inj : Function.Injective x := fun a b e => hx.1.1 (congrArg Prod.fst e)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

theorem sheet_order (q : ℕ) (J : Type) [Fintype J] :
    Fintype.card (Token q J) = Fintype.card J * 9^q := by
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,d]

theorem sheet_iff (hr : r = k+3) (v : Fin r → Token q J) :
    v ∈ ordered r (sheet σ T) ↔ ∃ loc : Role k ≃ Fin r, Realizes σ T (v ∘ loc) := by
  rw [ordered_view,sheet,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨x,eq,hx⟩
    have lift (a : Role k) : ∃ i, v i = x a := by
      obtain ⟨i,_,e⟩ := mem_image.mp (show x a ∈ univ.image v by
        rw [← eq]; exact mem_image_of_mem x (mem_univ _))
      exact ⟨i,e⟩
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice lift
    have inj : Function.Injective f := by
      intro i j e
      exact hx.1.1 (congrArg Prod.fst ((hf i).symm.trans ((congrArg v e).trans (hf j))))
    have b := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega⟩
    exact ⟨Equiv.ofBijective f b,by rw [show v ∘ Equiv.ofBijective f b = x from funext hf]; exact hx⟩
  rintro ⟨loc,h⟩
  exact ⟨v ∘ loc,by rw [← image_image,image_univ_of_surjective loc.surjective],h⟩

end FormalResearch.Discrete.Tight.Star
