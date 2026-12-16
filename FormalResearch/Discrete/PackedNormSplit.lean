import FormalResearch.Discrete.PackedNormPoint

/-!
# The unique norm coefficient of any quadratic lift
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l t : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

omit [CharP K 3] [Fintype K] in
theorem norm_prefix_zero (x : Fin (3*l) → K) (w : Moments x) :
    ∑ i, curve β l (x i) = 0 := by
  funext i
  let u := grid (2*s) (2*l-1) i
  have y := w (powerIndex u.1.val) (by rw [Fintype.card_fin];unfold powerIndex;omega)
  have d := congrFun ((map_sum β _ _).symm.trans ((congrArg β y).trans β.map_zero)) u.2
  simpa only [Finset.sum_apply,curve,Pi.zero_apply] using d

theorem norm_constant {ι : Type} [Fintype ι] (d : 3 ∣ Fintype.card ι) (c : Signal t) :
    ∑ _i : ι, c = 0 := by
  funext j
  obtain ⟨n,v⟩ := d
  simp only [Finset.sum_apply,sum_const,card_univ,nsmul_eq_mul,v,Nat.cast_mul,
    Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul,Pi.zero_apply]

theorem norm_model {f : K → Signal t} (c : Signal t)
    (L : Signal (2*s*(2*l-1)) →+ Signal t) (B : normFixed K s →+ Signal t)
    (a : ∀ x, f x=c+L (curve β l x)+B (normSymbol β x)) :
    FactorsOn β l f B := by
  intro x w
  simp only [a,sum_add_distrib,← map_sum,norm_prefix_zero β x w,
    norm_constant (ι:=Fin (3*l)) (by rw [Fintype.card_fin]; exact dvd_mul_right _ _) c,
    map_zero,zero_add]

theorem norm_split (h : 2*(3*l-1)=3^s+1) (e : 2 ≤ s)
    (f : K → Signal t) (p : ∀ i, Grade 2 (fun x => f x i)) :
    ∃ L : Signal (2*s*(2*l-1)) →+ Signal t,
      ∃ B : normFixed K s →+ Signal t,
      (∀ x, f x=f 0+L (curve β l x)+B (normSymbol β x)) ∧ FactorsOn β l f B := by
  obtain ⟨A,w⟩ := norm_affine β h e f p
  let L : Signal (2*s*(2*l-1)) →+ Signal t :=
    ⟨⟨fun x => A (x,0),A.map_zero⟩,fun x y => by
      simpa only [Prod.mk_add_mk,zero_add] using A.map_add (x,0) (y,0)⟩
  let B : normFixed K s →+ Signal t :=
    ⟨⟨fun x => A (0,x),A.map_zero⟩,fun x y => by
      simpa only [Prod.mk_add_mk,zero_add] using A.map_add (0,x) (0,y)⟩
  have d : ∀ x, f x=f 0+L (curve β l x)+B (normSymbol β x) := by
    intro x
    rw [w x,add_assoc]
    change _ = f 0 + (A (_,0) + A (0,_))
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    rfl
  exact ⟨L,B,d,norm_model β _ _ _ d⟩

end FormalResearch.Discrete.Tight.Packed
