import FormalResearch.Discrete.PackedPeakTrace

/-!
# Explicit Artin–Schreier coordinates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {i t : K}

omit [Fintype K] [CharP K 3] in
theorem peak_i (h : i^2= -1) : i^3= -i ∧ i^9=i ∧ i^27= -i ∧ i^10= -1 ∧ i^28=1 := by
  have a : i^3= -i := by rw [pow_succ,h,neg_one_mul]
  have b : i^9=i := by rw [show 9=3*3 by decide,pow_mul,a,show (-i)^3= -(i^3) by ring,a,neg_neg]
  have c : i^27= -i := by rw [show 27=9*3 by decide,pow_mul,b,a]
  exact ⟨a,b,c,by rw [pow_succ,b,← sq,h],by rw [pow_succ,c,neg_mul,← sq,h,neg_neg]⟩

omit [Fintype K] in
theorem peak_t (h : t^3=t+1) : t^9=t-1 ∧ t^27=t := by
  have a : t^9=t-1 := by
    rw [show 9=3*3 by decide,pow_mul,h,add_pow_char _ _ 3,h,one_pow,add_assoc,plane_double]
    exact (sub_eq_add_neg _ _).symm
  exact ⟨a,by rw [show 27=9*3 by decide,pow_mul,a,sub_pow_char (p:=3),h,one_pow,add_sub_cancel_right]⟩

theorem peak_root (q : Fintype.card K=729) : ∃ t : K, t^3=t+1 := by
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=13) (by rw [q];decide)
  let x : K := u
  have d : x^27=x := by
    rw [pow_succ,show 26=13*2 by decide,pow_mul,show x^13=1 from orbit_unity r,one_pow,one_mul]
  let y := x^3-x
  have n : y≠0 := by
    intro a
    have b : x^2=1 := by
      apply mul_right_cancel₀ (show x≠0 from u.ne_zero)
      rw [← pow_succ,one_mul];exact sub_eq_zero.mp a
    have t : u^2=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using b)
    have e := Nat.le_of_dvd (by decide : 0<2) (orderOf_dvd_iff_pow_eq_one.mpr t)
    omega
  let z := y^3-y
  have e : z^3=z := by
    have v : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
    unfold z y
    simp only [sub_pow_char (p:=3)]
    calc
      _ = (x^3)^3-x^3-(x^3-x)+(x^27-x) + 3*(x^3-(x^3)^3) := by ring
      _ = _ := by rw [d,v];ring
  have w (a b : K) (r : b=a^3-a) (g : b^3=b) (p : b≠0) : (a/b)^3=a/b+1 := by
    rw [div_pow,g,div_eq_iff p,add_mul,div_mul_cancel₀ _ p,one_mul,r]
    ring
  by_cases b : z=0
  · exact ⟨x/y,w x y rfl (sub_eq_zero.mp b) n⟩
  exact ⟨y/z,w y z rfl e b⟩

end FormalResearch.Discrete.Tight.Packed
