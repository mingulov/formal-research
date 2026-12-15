import FormalResearch.Discrete.TightHost
import Mathlib.Data.Fintype.Perm

/-!
# The usual normalization for simple uniform hypergraphs

Each unordered r-edge has exactly r! orderings. The resulting density
uses (r! |G|)/n^r, as opposed to dividing |G| by a binomial coefficient.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Finset
open scoped Classical

variable {V : Type} {r : ℕ}

def toEdge {e : Finset V} (x : {x : Fin r → V // univ.image x = e}) (j : Fin r) : ↥e :=
  ⟨x.val j,by simpa only [x.property] using mem_image_of_mem x.val (mem_univ j)⟩

theorem toEdge_bijective {e : Finset V} (he : e.card = r)
    (x : {x : Fin r → V // univ.image x = e}) : Function.Bijective (toEdge x) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_coe,he]⟩
  intro y
  have a : y.val ∈ univ.image x.val := by rw [x.property]; exact y.property
  obtain ⟨j,_,hj⟩ := mem_image.mp a
  exact ⟨j,Subtype.ext hj⟩

def orderings {e : Finset V} (he : e.card = r) :
    {x : Fin r → V // univ.image x = e} ≃ (Fin r ≃ ↥e) where
  toFun x := Equiv.ofBijective (toEdge x) (toEdge_bijective he x)
  invFun u := ⟨fun j => (u j).val,by
    ext y
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (u j).property
    intro hy
    obtain ⟨j,hj⟩ := u.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext (fun j => rfl)

theorem ordered_card [Fintype V] {G : Finset (Finset V)} (hg : ∀ e ∈ G, e.card = r) :
    (ordered r G).card = r.factorial * G.card := by
  let f : (Fin r → V) → Finset V := fun x => univ.image x
  have equiv := Equiv.sigmaSubtypeFiberEquivSubtype f
    (p:=fun x => x ∈ ordered r G) (q:=fun e => e ∈ G)
    (fun x => by simp [ordered,f])
  rw [← Fintype.card_coe,← Fintype.card_congr equiv,Fintype.card_sigma]
  trans ∑ _e : ↥G, r.factorial
  · apply sum_congr rfl
    intro e _
    have h := hg _ e.property
    have eq : Fintype.card (Fin r) = Fintype.card ↥e.val := by
      rw [Fintype.card_fin,Fintype.card_coe,h]
    exact (Fintype.card_congr (orderings h)).trans
      ((Fintype.card_equiv (Fintype.equivOfCardEq eq)).trans (by rw [Fintype.card_fin]))
  simp [mul_comm]

/-- The upper exponent bound in simple uniform hypergraph notation. -/
theorem tight_uniform [Fintype V] [Nonempty V] {G : Finset (Finset V)}
    (hg : ∀ e ∈ G, e.card = r) (hr : 2 ≤ r) (m : ℕ) :
    (((r.factorial * G.card : ℕ):ℝ) / (Fintype.card V:ℝ)^r) ^
      (r*(m+2) + (r+1)*2^r - 4*r) ≤
      (cycleHoms r m G : ℝ) / (Fintype.card V:ℝ)^((m+2)*r) := by
  rw [← ordered_card hg]
  exact tight_hypergraph _ hr m

/-- Uniformity three: at most twenty extra powers at every length. -/
theorem triple_cycle [Fintype V] [Nonempty V] {G : Finset (Finset V)}
    (hg : ∀ e ∈ G, e.card = 3) (m : ℕ) :
    (((6 * G.card : ℕ):ℝ) / (Fintype.card V:ℝ)^3) ^ (3*(m+2) + 20) ≤
      (cycleHoms 3 m G : ℝ) / (Fintype.card V:ℝ)^((m+2)*3) := by
  have h := tight_uniform hg (by decide) m
  rw [show 3*(m+2) + (3+1)*2^3 - 4*3 = 3*(m+2)+20 by omega] at h
  exact h

end FormalResearch.Discrete.Tight
