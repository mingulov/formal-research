import FormalResearch.Discrete.PackedArcSpecial

/-!
# Every ternary-valued function misses some affine copy of one six-point seed
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {c : ℕ → K} {h d : ℕ}

theorem arc_relations (q : Fintype.card K=729) (s : ArcSafe c) :
    ArcRelations c := by
  intro h d a p i₀ u l b
  let y := h+d
  let C (v : K) (m : ℕ) :=
    c m*arcRow m v * (c (arcMate y m)*arcRow (arcMate y m) v)
  have r : ∑ v : K, v^(728-h)*(∑ m ∈ Icc 1 728, C v m)=0 := by
    unfold C
    simp only [arc_weighted q s (show y≤1456 by unfold y;omega),← Finset.sum_mul]
    rw [arc_short_sum q (by omega),if_neg (by omega : 728-h≠728),zero_mul]
  simp only [mul_sum] at r
  rw [sum_comm] at r
  apply neg_eq_zero.mp
  rw [← sum_neg_distrib]
  refine Eq.trans ?_ r
  apply sum_congr rfl
  intro i hi
  let j := arcMate y i
  have w (v : K) : v^(728-h)*C v i = (c i*c j)*(v^(728-h)*(arcRow i v*arcRow j v)) := by
    unfold C j;ring
  simp only [w,← mul_sum]
  rw [arc_product q p (mem_Icc.mpr ⟨i₀,u⟩) l b hi (show j=arcMate (h+d) i from rfl),mul_neg]

theorem arc_scalar (q : Fintype.card K=729) {i t : K} (r : t^3=t+1) (g : i^2= -1)
    (f : K → K) (p : ∀ x, (f x)^3=f x) :
    ∃ v z : K, z≠0 ∧ ∑ j, f (z*(sixSeed i t j+v))=0 := by
  obtain ⟨c,k⟩ := arc_expand q f
  have cl := arc_closed q c (by intro x;rw [k,sub_pow_char,p,p])
  by_contra! bad
  have s : ArcSafe c := by
    intro v z w
    have e := arc_aggregate r g c v z
    simp only [k,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    have a : ((6:ℕ):K)=0 := by rw [CharP.cast_eq_mod K 3];exact Nat.cast_zero
    rw [a,zero_mul,sub_zero] at e
    let A := ∑ j, f (z*(sixSeed i t j+v))
    have b : A^3=A := by unfold A;rw [sum_pow_char];simp only [p]
    have l : A^2=1 := by
      apply mul_right_cancel₀ (show A≠0 from bad v z w)
      rw [← pow_succ,one_mul,b]
    rw [← e]
    exact l
  exact arc_contradiction cl (arc_relations q s) (fun m => arcRow m 0)
    ((arc_weighted q s (by decide : 728≤1456) 0).trans (if_pos (dvd_refl _)))

end FormalResearch.Discrete.Tight.Packed
