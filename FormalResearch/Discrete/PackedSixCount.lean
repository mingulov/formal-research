import FormalResearch.Discrete.PackedSixUnique

/-!
# Exact ordered six-return count in every compatible field
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

abbrev SixReturns (K : Type) [Field K] :=
  {x : Fin 6 → K // Moments x ∧ Function.Injective x}

abbrev SixParams (K : Type) [Field K] :=
  K × {z : K // z ≠ 0} × {i : K // i^2= -1} × {t : K // t^9 ≠ t}

variable {K : Type} [Field K] [CharP K 3] {i : K}

def sixBuild (p : SixParams K) : SixReturns K :=
  ⟨sixChart p.1 p.2.1.val p.2.2.1.val p.2.2.2.val,six_chart p.2.2.1.property _ _ _,
   (six_distinct p.2.2.1.property _ _ _).mpr ⟨p.2.1.property,p.2.2.2.property⟩⟩

theorem six_bijection (h : i^2= -1) : Function.Bijective (sixBuild (K:=K)) := by
  constructor
  · rintro ⟨v,z,j,t⟩ ⟨r,w,k,u⟩ e
    obtain ⟨p,q,a,b⟩ := six_unique j.property k.property t.property z.property
      (congrArg Subtype.val e)
    exact Prod.ext p (Prod.ext (Subtype.ext q)
      (Prod.ext (Subtype.ext a) (Subtype.ext b)))
  rintro ⟨x,m,f⟩
  obtain ⟨v,z,j,t,a,b,c,e⟩ := six_cover h x m f
  exact ⟨⟨v,⟨z,a⟩,⟨j,b⟩,⟨t,c⟩⟩,Subtype.ext e.symm⟩

variable [Fintype K]

omit [CharP K 3] in
theorem six_root (p : 8 ∣ Fintype.card K-1) : ∃ i : K, i^2= -1 := by
  obtain ⟨u,a⟩ := orbit_root ((by decide : 4 ∣ 8).trans p)
  have b : ((u:K)^2)^2=1 := by rw [← pow_mul,orbit_unity a]
  refine ⟨u,(sq_eq_one_iff.mp b).resolve_left ?_⟩
  intro e
  have c : u^2=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using e)
  have r := Nat.le_of_dvd (by decide : 0<2) (orderOf_dvd_iff_pow_eq_one.mpr c)
  omega

theorem six_two (h : i^2= -1) : Fintype.card {j : K // j^2= -1}=2 := by
  rw [Fintype.card_subtype,card_eq_two]
  refine ⟨i,-i,?_,?_⟩
  · intro e
    have z : i+i=0 := add_eq_zero_iff_eq_neg.mpr e
    have d : i=0 := by rw [plane_double,neg_eq_zero] at z;exact z
    simp [d] at h
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  rw [← h,sq_eq_sq_iff_eq_or_eq_neg]

theorem six_nine (p : 8 ∣ Fintype.card K-1) :
    Fintype.card {t : K // t^9=t}=9 := by
  rw [Fintype.card_subtype]
  apply le_antisymm
  · let P := (X^9-X : K[X])
    have d : P.natDegree=9 := FiniteField.X_pow_card_sub_X_natDegree_eq K (by decide)
    have n : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K (by decide : 1<9)
    refine (card_le_degree_of_subset_roots (p:=P) ?_).trans_eq d
    intro z hz
    have e : z^9=z := (mem_filter.mp hz).2
    rw [mem_roots n,IsRoot]
    simp [P,e]
  obtain ⟨u,m⟩ := orbit_root p
  let x := orbitList u 1 8
  have w : Function.Injective x := orbit_injective (z:=(1:K)) m (l:=3) (by decide) one_ne_zero
  have b : (univ.image x).card=9 := by rw [card_image_of_injective _ w,card_univ,Fintype.card_fin]
  refine b.symm.trans_le (card_le_card ?_)
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold x
  refine Fin.cases ?_ ?_ a
  · simp [orbitList]
  intro j
  simp only [orbitList,Fin.cons_succ,one_mul]
  rw [show 9=8+1 by decide,pow_succ,pow_right_comm,orbit_unity m,one_pow,one_mul]

theorem six_count (p : 8 ∣ Fintype.card K-1) :
    Fintype.card (SixReturns K) =
      2*Fintype.card K*(Fintype.card K-1)*(Fintype.card K-9) := by
  obtain ⟨i,h⟩ := six_root p
  rw [← Fintype.card_of_bijective (six_bijection h)]
  unfold SixParams
  simp only [Fintype.card_prod,six_two h]
  rw [Fintype.card_subtype_compl (fun z : K => z=0),Fintype.card_subtype_eq,
    Fintype.card_subtype_compl (fun t : K => t^9=t),six_nine p]
  ring

end FormalResearch.Discrete.Tight.Packed
