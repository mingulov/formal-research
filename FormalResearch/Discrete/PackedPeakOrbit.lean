import FormalResearch.Discrete.PackedPeakDifference

/-!
# All low-error coefficient pairs form one signed scale orbit
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {u v A B : K} {T : K →+ Trice}

def PeakOptimal (A B : K) : Prop :=
  ∃ c : K, c≠0 ∧ ((A=c^10 ∧ B= -c^28) ∨ (A= -c^10 ∧ B=c^28))

omit [Algebra Trice K] in
theorem peak_canonical (q : Fintype.card K=729) (a : u≠0) (b : v^27=v)
    (e : peakLinear u v 1=0) {y : K} (d : y^3≠y) (h : peakLinear u v y=0) :
    PeakOptimal u v := by
  obtain ⟨z,n,w,t,g⟩ := peak_difference q a b e d h
  let c := z^9
  have j : c≠0 := pow_ne_zero _ n
  have f : c^3=z := by unfold c;rw [← pow_mul];exact w
  have l : c^27=c := by unfold c;rw [pow_right_comm,w]
  have k : peakTr c=0 := by
    unfold c
    rw [show z^9=(z^3)^3 by rw [← pow_mul],peak_tr_cube,peak_tr_cube,t];simp
  have m : u^2=(c^10)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 n)
    rw [← mul_pow,← mul_pow,g,← f,← pow_add,← pow_mul]
    exact (mul_right_cancel₀ j (by rw [← pow_succ,one_mul];exact l)).symm
  have r := (peak_fixed q b e).2
  have s := peak_signed l k
  refine ⟨c,j,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp m with m|m
  · exact Or.inl ⟨m,by rw [r,m,s]⟩
  exact Or.inr ⟨m,by rw [r,m,show (-(c^10))^3= -((c^10)^3) by ring,← neg_add,s,neg_neg]⟩

theorem peak_optimal (q : Fintype.card K=729) (p : PeakReader T) (d : B^27=B)
    (e : stripMass (peakForm T A B) 0<225) : PeakOptimal A B := by
  obtain ⟨x,y,n,h,a,b⟩ := peak_normalize q p d e
  have w : (B*x^28)^27=B*x^28 := by rw [mul_pow,d,peak_norm q]
  have z : A*x^10≠0 := by
    intro r
    have v := (peak_fixed q w a).2
    rw [r,zero_pow (by decide),zero_add] at v
    have s := (mul_eq_zero.mp r).resolve_right (pow_ne_zero _ n)
    have t := (mul_eq_zero.mp v).resolve_right (pow_ne_zero _ n)
    simp [s,t,peakForm,strip_mass,q] at e
  obtain ⟨c,j,u⟩ := peak_canonical q z w a h b
  refine ⟨c/x,div_ne_zero j n,?_⟩
  rw [div_pow,div_pow,← neg_div,← neg_div,eq_div_iff (pow_ne_zero _ n),
    eq_div_iff (pow_ne_zero _ n),eq_div_iff (pow_ne_zero _ n),eq_div_iff (pow_ne_zero _ n)]
  exact u

end FormalResearch.Discrete.Tight.Packed
