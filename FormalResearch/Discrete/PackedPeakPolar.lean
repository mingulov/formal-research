import FormalResearch.Discrete.PackedPeakDescent

/-!
# The self-adjoint trinomial of a reduced form
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {A B : K} {T : K →+ Trice}

def peakLinear (A B x : K) := A*x^9-B*x^27+A^81*x^81

theorem peak_polar (q : Fintype.card K=729) (p : PeakReader T) (d : B^27=B)
    (A x y : K) :
    polar (peakForm T A B) x y=T (peakLinear A B x*y) := by
  have a : T (A*x*y^9)=T (A^81*x^81*y) := by
    have w : T ((A*x*y^9)^81)=T (A*x*y^9) := peak_reader_frob q p _ 4
    rw [← w,mul_pow,mul_pow,← pow_mul,show 9*81=Fintype.card K from q.symm,
      FiniteField.pow_card]
  have b : T (B*x*y^27)=T (B*x^27*y) := by
    have w : T ((B*x*y^27)^27)=T (B*x*y^27) := peak_reader_frob q p _ 3
    rw [← w,mul_pow,mul_pow,d,peak_conj q]
  rw [polar,peakForm,peakForm,peakForm,← map_sub,← map_sub]
  have e : A*(x+y)^10+B*(x+y)^28-(A*x^10+B*x^28)-(A*y^10+B*y^28)=
      A*x^9*y+(B*x^27*y+B*x*y^27)+A*x*y^9 := by
    rw [pow_succ (x+y) 9,pow_succ (x+y) 27,
      show (x+y)^9=x^9+y^9 from add_pow_char_pow _ _ 3 2,
      show (x+y)^27=x^27+y^27 from add_pow_char_pow _ _ 3 3]
    ring
  rw [e,map_add,map_add,map_add,a,b,plane_double,peakLinear,add_mul,sub_mul,
    map_add,map_sub,sub_eq_add_neg]

theorem peak_radical (q : Fintype.card K=729) (p : PeakReader T) (d : B^27=B)
    {x : K} (m : x∈stripRadical (peakForm T A B)) : peakLinear A B x=0 := by
  obtain ⟨t,h⟩ := peak_root q
  apply strip_separate (peak_nonzero p h)
  intro y
  rw [← peak_polar q p d,zero_mul,map_zero,polar,(mem_filter.mp m).2 y]
  abel

omit [CharP K 3] [Algebra Trice K] in
theorem peak_linear_scale (q : Fintype.card K=729) (A B x y : K) :
    peakLinear (A*x^10) (B*x^28) y=x*peakLinear A B (x*y) := by
  have e : (x^10)^81=x^82 := by
    rw [← pow_mul,show 10*81=Fintype.card K+81 by rw [q],pow_add,
      FiniteField.pow_card]
    ring
  simp only [peakLinear,mul_pow,e]
  ring

end FormalResearch.Discrete.Tight.Packed
