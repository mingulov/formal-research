import FormalResearch.Discrete.PackedStripCliff

/-!
# Absolute trace at order 729
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3]

def peakTr (x : K) := x+x^3+x^9
def peakAbs (x : K) := peakTr (x+x^27)

theorem peak_tr_add (a b : K) : peakTr (a+b)=peakTr a+peakTr b := by
  rw [peakTr,add_pow_char _ _ 3,show (a+b)^9=a^9+b^9 from add_pow_char_pow _ _ 3 2]
  unfold peakTr
  ring

theorem peak_tr_cube (a : K) : peakTr (a^3)=(peakTr a)^3 := by
  rw [peakTr,peakTr,add_pow_char _ _ 3,add_pow_char _ _ 3]
  ring

theorem peak_tr_base {a : K} (h : a^27=a) : (peakTr a)^3=peakTr a := by
  rw [← peak_tr_cube,peakTr,peakTr,← pow_mul,← pow_mul,show 3*9=27 by decide,h]
  ring

theorem peak_abs_add (a b : K) : peakAbs (a+b)=peakAbs a+peakAbs b := by
  rw [peakAbs,show (a+b)^27=a^27+b^27 from add_pow_char_pow _ _ 3 3,
    add_add_add_comm,peak_tr_add]
  rfl

variable [Fintype K] [Algebra Trice K] {n : ℕ}

omit [Algebra Trice K] [CharP K 3] in
theorem peak_conj (q : Fintype.card K=729) (a : K) : (a^27)^27=a := by
  rw [← pow_mul,show 27*27=Fintype.card K from q.symm,FiniteField.pow_card]

omit [Algebra Trice K] in
theorem peak_abs_base (q : Fintype.card K=729) (a : K) : (peakAbs a)^3=peakAbs a := by
  apply peak_tr_base
  rw [show (a+a^27)^27=a^27+(a^27)^27 from add_pow_char_pow _ _ 3 3,peak_conj q,add_comm]

def PeakReader (T : K →+ Trice) : Prop := ∀ x, algebraMap Trice K (T x)=peakAbs x

theorem peak_reader (β : K ≃ₗ[Trice] Signal 6) : ∃ T : K →+ Trice, PeakReader T := by
  obtain ⟨D,w⟩ := norm_prime_section (s:=3) β
  let F : K →+ K := ⟨⟨peakAbs,by simp [peakAbs,peakTr]⟩,peak_abs_add⟩
  refine ⟨D.comp F,?_⟩
  intro x
  let t := peakAbs x
  have a : t*(t^2-1)=0 := by
    calc
      _ = t^3-t := by ring
      _ = 0 := sub_eq_zero.mpr (peak_abs_base (orbit_field_size β) x)
  have r : ∃ v, algebraMap Trice K v=t := by
    rw [mul_eq_zero,sub_eq_zero,sq_eq_one_iff] at a
    rcases a with h|h|h
    · exact ⟨0,by rw [map_zero,h]⟩
    · exact ⟨1,by rw [map_one,h]⟩
    exact ⟨-1,by rw [map_neg,map_one,h]⟩
  obtain ⟨v,h⟩ := r
  change algebraMap Trice K (D t)=t
  rw [← h,w]

theorem peak_reader_frob (q : Fintype.card K=729) {T : K →+ Trice}
    (p : PeakReader T) (x : K) (n : ℕ) : T (x^(3^n))=T x := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ, pow_mul,← h]
    apply (algebraMap Trice K).injective
    rw [p,p,peakAbs,pow_right_comm _ 3 27,← add_pow_char _ _ 3,peak_tr_cube]
    exact peak_abs_base q _

end FormalResearch.Discrete.Tight.Packed
