import FormalResearch.Quantum.SevenSecant

/-!
# The exact linear reflection on centered seventh-order moments

We keep the price factor on the transformed offset. This makes
the linear part independent of either entropy.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def spin (X : Offset) : Offset :=
  ⟨(168*X.a+24*X.b-70*X.c-30*X.d-24*X.e-12*X.f-48*X.g)/45,
   (216*X.a-72*X.b-90*X.c-90*X.d+72*X.e+36*X.f+144*X.g)/45,
   (-1152*X.a+144*X.b-195*X.c-45*X.d-144*X.e+468*X.f+252*X.g)/45,
   (432*X.a-864*X.b+45*X.c-45*X.d+144*X.e-828*X.f-612*X.g)/45,
   (-396*X.a+252*X.b-60*X.c+288*X.e-36*X.f-144*X.g)/45,
   (45*X.c-45*X.d+180*X.f-180*X.g)/45,
   (-396*X.a+252*X.b-15*X.c-45*X.d-72*X.e-216*X.f+36*X.g)/45⟩

def tip (t v r : ℝ) : Offset :=
  ⟨(r*(6+v)-8*t-24)/9, (r*(3+8*v)+8*t-24)/9,16,16*t,4*(1-t),0,4*(1-t)⟩

theorem spin_add (X Y : Offset) : spin (X.add Y) = (spin X).add (spin Y) := by
  simp only [spin,Offset.add,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem spin_scaled (X : Offset) (t : ℝ) : spin (X.scaled t) = (spin X).scaled t := by
  simp only [spin,Offset.scaled,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

set_option maxHeartbeats 1300000 in
theorem spin_twice (X : Offset) : spin (spin X) = X.scaled 64 := by
  simp only [spin,Offset.scaled,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem spin_tip {r s : ℝ} (t v : ℝ) (e : r*s = 64) :
    spin (tip t v r) = (tip v t s).scaled (-r) := by
  simp only [spin,tip,Offset.scaled,Offset.mk.injEq]
  exact ⟨by linarith only [e,congrArg (fun x => x*t) e],
    by linarith only [e,congrArg (fun x => x*t) e],
    by ring,by ring,by ring,by ring,by ring⟩

set_option maxHeartbeats 800000 in
theorem spin_tax (X : Offset) (t v r : ℝ) :
    score X (tip t v r) + tax (spin X) t = r*tax X v := by
  simp only [score,tip,spin,tax]
  ring

def ratio (t v : ℝ) := 64*fac t/(h t*fac v)

variable {t v : ℝ}

theorem Pair.ratio_pos (p : Pair t v) : 0 < ratio t v :=
  div_pos (mul_pos (by norm_num) (fac_pos p.x0)) (mul_pos (h_pos p.x0) (fac_pos p.y0))

theorem Pair.ratio_eq (p : Pair t v) : width t*ratio t v = h t*width v := by
  rw [ratio,← mul_div_assoc,div_eq_iff (mul_pos (h_pos p.x0) (fac_pos p.y0)).ne']
  linarith only [p.width_eq]

theorem Pair.ratio_flip (p : Pair t v) : ratio t v * ratio v t = 64 := by
  rw [ratio,ratio,div_mul_div_comm,div_eq_iff
    (mul_pos (mul_pos (h_pos p.x0) (fac_pos p.y0)) (mul_pos (h_pos p.y0) (fac_pos p.x0))).ne']
  linarith only [congrArg (fun z => z*fac t*fac v) p.eq]

end FormalResearch.Quantum.Renyi.Lower.Seven
