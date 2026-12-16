import FormalResearch.Discrete.PackedSixPrefix

/-!
# Bounding the codimension of a Frobenius difference
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial
variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k j : ℕ}

omit [CharP K 3] [Algebra Trice K] in
theorem six_fixed_bound (c : Fintype.card K=3^k) (j : ℕ) :
    Fintype.card {x : K // x^(3^j)=x} ≤ 3^(Nat.gcd k j) := by
  have pos : 0<k := by
    have s := Fintype.one_lt_card (α:=K)
    by_contra! z
    rw [show k=0 by omega,pow_zero] at c
    omega
  have p : 1 < (3:ℕ)^(Nat.gcd k j) :=
    Nat.one_lt_pow (Nat.gcd_pos_of_pos_left _ pos).ne' (by decide)
  let P := (X^(3^(Nat.gcd k j))-X : K[X])
  have d : P.natDegree=3^(Nat.gcd k j) := FiniteField.X_pow_card_sub_X_natDegree_eq K p
  have n : P≠0 := FiniteField.X_pow_card_sub_X_ne_zero K p
  rw [Fintype.card_subtype]
  refine (card_le_degree_of_subset_roots (p:=P) ?_).trans_eq d
  intro z hz
  have u : Function.IsPeriodicPt (fun x : K => x^3) k z := by
    rw [Function.IsPeriodicPt,Function.IsFixedPt,pow_iterate,← c]
    exact FiniteField.pow_card _
  have w : Function.IsPeriodicPt (fun x : K => x^3) j z := by
    rw [Function.IsPeriodicPt,Function.IsFixedPt,pow_iterate]
    exact (mem_filter.mp hz).2
  have a := u.gcd w
  rw [Function.IsPeriodicPt,Function.IsFixedPt,pow_iterate] at a
  rw [mem_roots n,IsRoot]
  simp [P,a]

def sixFrob (j : ℕ) : K →ₗ[Trice] K where
  toFun x := x^(3^j)-x
  map_add' x y := by rw [add_pow_char_pow];ring
  map_smul' r x := by
    have y : r^(3^j)=r := by
      simpa only [show Fintype.card Trice=3 from ZMod.card _] using FiniteField.pow_card_pow j r
    simp only [RingHom.id_apply,Algebra.smul_def,mul_pow,← map_pow,y,mul_sub]

theorem six_quotient (c : Fintype.card K=3^k) (j : ℕ) :
    ∃ n ≤ Nat.gcd k j, ∃ L : K →ₗ[Trice] Signal n,
      ∀ x, L x=0 ↔ ∃ y : K, y^(3^j)-y=x := by
  let g := sixFrob (K:=K) j
  let W := LinearMap.range g
  let n := Module.finrank Trice (K ⧸ W)
  have d : n ≤ Nat.gcd k j := by
    have a := Fintype.card_le_of_injective
      (fun x : g.ker => (⟨x.val,sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩ :
        {x : K // x^(3^j)=x})) (fun _ _ e => Subtype.ext (congrArg (fun y : {x : K // x^(3^j)=x} => y.val) e))
    have r := a.trans (six_fixed_bound c j)
    rw [Module.card_eq_pow_finrank (K:=Trice),show Fintype.card Trice=3 from ZMod.card _,
      Nat.pow_le_pow_iff_right (by decide : 1<3)] at r
    have f := g.finrank_range_add_finrank_ker
    have w := W.finrank_quotient_add_finrank
    unfold n
    unfold W at w ⊢
    omega
  let β := (Module.finBasis Trice (K ⧸ W)).equivFun
  refine ⟨n,d,β.toLinearMap.comp W.mkQ,?_⟩
  intro x
  change β (W.mkQ x)=0 ↔ _
  rw [map_eq_zero_iff β β.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

end FormalResearch.Discrete.Tight.Packed
