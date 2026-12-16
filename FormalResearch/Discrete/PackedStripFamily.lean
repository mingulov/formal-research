import FormalResearch.Discrete.PackedStripRatio

/-!
# The exact global quadratic optimum at every width
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {s t l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem strip_family_bound (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : t≤s)
    {f : K → Signal t} {B : normFixed K s →+ Signal t} (e : FactorsOn β l f B) :
    Fintype.card (StripReturns K l)*(3^(s-t)-1) ≤ (3^s-1)*stripMiss l f ∧
    ((3^s-1)*stripMiss l f=Fintype.card (StripReturns K l)*(3^(s-t)-1) ↔
      Function.Surjective B) := by
  obtain ⟨u,w⟩ := strip_size β h p d B
  let N := Fintype.card (StripReturns K l)
  have j : 0<N := Fintype.card_pos_iff.mpr (strip_witness β h)
  have v : N*(3^(s-t)-1)+N=N*3^(s-t) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 0<(3:ℕ)^(s-t) by positivity)]
  have g := strip_order_ratio β h p e
  refine ⟨?_,?_⟩
  · exact Nat.le_of_add_le_add_right (v.trans_le ((Nat.mul_le_mul_left N u).trans_eq g.symm))
  rw [← w]
  constructor
  · intro m
    exact Nat.eq_of_mul_eq_mul_left j (g.symm.trans ((congrArg (· + N) m).trans v))
  intro m
  exact Nat.add_right_cancel (g.trans ((congrArg (N*·) m).trans v.symm))

include β in
/-- At every width t≤s, the optimal fraction of ordered distinct returns
missed is exactly (3^(s-t)-1)/(3^s-1). The characterization uses the
canonical additive factor, independently of the representatives. -/
theorem strip_family (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : t≤s) :
    ∃ f : K → Signal t, (∀ j, Grade 2 (fun z => f z j)) ∧
      (3^s-1)*stripMiss l f=Fintype.card (StripReturns K l)*(3^(s-t)-1) ∧
      ∀ g : K → Signal t, (∀ j, Grade 2 (fun z => g z j)) →
        stripMiss l f≤stripMiss l g ∧
        (stripMiss l g=stripMiss l f ↔
          ∃ B : normFixed K s →+ Signal t, FactorsOn β l g B ∧ Function.Surjective B) := by
  obtain ⟨f,v,A,e,u⟩ := strip_truncate β h p d
  have y := (strip_family_bound β h p d e).2.mpr u
  refine ⟨f,v,y,?_⟩
  intro g r
  obtain ⟨B,q⟩ := norm_factor β h p g r
  obtain ⟨a,b⟩ := strip_family_bound β h p d q
  have z : 0<(3:ℕ)^s-1 := by
    have t := Nat.pow_le_pow_right (by decide : 0<3) p
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) t)
  refine ⟨Nat.le_of_mul_le_mul_left (y.trans_le a) z,?_,?_⟩
  · intro w
    exact ⟨B,q,b.mp (by rw [w,y])⟩
  rintro ⟨C,j,w⟩
  rw [norm_factor_unique β h j q] at w
  exact Nat.eq_of_mul_eq_mul_left z ((b.mpr w).trans y.symm)

end FormalResearch.Discrete.Tight.Packed
