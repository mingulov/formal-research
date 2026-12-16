import FormalResearch.Discrete.PackedBeamSymmetry

/-!
# Fifth-power labels and the order-729 inverse
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial
variable {K : Type} [Field K] [Fintype K]

def BeamLabels (K : Type) [Field K] (n : ℕ) :=
  ∃ g : Kˣ → Fin n, ∀ u v, g u=g v → (u:K)^5=(v:K)^5 → u=v

theorem beam_five (K : Type) [Field K] [Fintype K] : BeamLabels K 5 := by
  let S (a : K) := {x : K // x^5=a}
  have h (a : K) : Fintype.card (S a)≤5 := by
    unfold S
    rw [Fintype.card_subtype]
    let P := X^5-C a
    have t : P.natDegree=5 := natDegree_X_pow_sub_C
    have v : P≠0 := by intro y;rw [y,natDegree_zero] at t;omega
    refine (card_le_degree_of_subset_roots (p:=P) ?_).trans_eq t
    intro w hw
    rw [mem_roots v,IsRoot]
    simp [P,(mem_filter.mp hw).2]
  let g (a : K) (x : S a) := Fin.castLE (h a) (Fintype.equivFin (S a) x)
  have t (a b : K) (u : S a) (v : S b) (d : g a u=g b v) (m : a=b) : u.val=v.val := by
    subst b
    have z := congrArg Fin.val d
    have y : Fintype.equivFin (S a) u=Fintype.equivFin (S a) v := Fin.ext z
    exact congrArg Subtype.val ((Fintype.equivFin (S a)).injective y)
  refine ⟨fun u => g ((u:K)^5) ⟨u,rfl⟩,?_⟩
  intro u v e m
  exact Units.ext (t _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ e m)

theorem beam_one (q : Fintype.card K=729) : BeamLabels K 1 := by
  have e (u : Kˣ) : ((u:K)^5)^437=(u:K) := by
    have h : (u:K)^728=1 := by simpa only [q] using
      FiniteField.pow_card_sub_one_eq_one _ u.ne_zero
    rw [← pow_mul,show 5*437=728*3+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul]
  refine ⟨fun _ => 0,?_⟩
  intro u v _ p
  exact Units.ext ((e u).symm.trans ((congrArg (fun z : K => z^437) p).trans (e v)))

end FormalResearch.Discrete.Tight.Packed
