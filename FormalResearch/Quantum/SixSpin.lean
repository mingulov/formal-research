import FormalResearch.Quantum.SixHalfHGT

/-!
# The exact linear reflection on centered sixth-order moments

We keep the price factor on the transformed offset. This makes
the linear part independent of either entropy.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Offset.add (X Y : Offset) : Offset :=
  ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.d+Y.d,X.e+Y.e,X.f+Y.f⟩

def Offset.scaled (X : Offset) (t : ℝ) : Offset :=
  ⟨t*X.a,t*X.b,t*X.c,t*X.d,t*X.e,t*X.f⟩

def spin (X : Offset) : Offset :=
  ⟨14/5*X.a+2/25*X.b-7/5*X.c-X.d/5-X.e/5-3/25*X.f,
   6*X.a-6/5*X.b-3*X.c-9/5*X.d+3*X.e+9/5*X.f,
   -16*X.a+8/15*X.b-3*X.c-X.d/5+3*X.e+X.f/5,
   8*X.a-128/15*X.b+X.c-X.d-17*X.e-11/5*X.f,
   X.c-X.d+X.e-X.f,
   -24*X.a+136/15*X.b-3*X.c-X.d/5-11*X.e+7/5*X.f⟩

def tip (t v r : ℝ) : Offset :=
  ⟨(r*(16+v)-26/5*t-46)/31, (r*(30*v+15)+30*t-78)/31, 8, 8*t, 0, 8*(1-t)⟩

theorem spin_add (X Y : Offset) : spin (X.add Y) = (spin X).add (spin Y) := by
  simp only [spin,Offset.add,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem spin_scaled (X : Offset) (t : ℝ) : spin (X.scaled t) = (spin X).scaled t := by
  simp only [spin,Offset.scaled,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem spin_twice (X : Offset) : spin (spin X) = X.scaled 32 := by
  simp only [spin,Offset.scaled,Offset.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem spin_tip {r s : ℝ} (t v : ℝ) (e : r*s = 32) :
    spin (tip t v r) = (tip v t s).scaled (-r) := by
  simp only [spin,tip,Offset.scaled,Offset.mk.injEq]
  exact ⟨by linarith only [e,congrArg (fun x => x*t) e],
    by linarith only [e,congrArg (fun x => x*t) e],
    by ring,by ring,by ring,by ring⟩

theorem spin_tax (X : Offset) (t v r : ℝ) :
    score X (tip t v r) + tax (spin X) t = r*tax X v := by
  simp only [score,tip,spin,tax]
  ring

def ratio (t v : ℝ) := 32*fac t/(h t*fac v)

variable {t v : ℝ}

theorem Pair.ratio_pos (p : Pair t v) : 0 < ratio t v :=
  div_pos (mul_pos (by norm_num) (fac_pos p.x0)) (mul_pos (h_pos p.x0) (fac_pos p.y0))

theorem Pair.ratio_eq (p : Pair t v) : width t*ratio t v = h t*width v := by
  rw [ratio,← mul_div_assoc,div_eq_iff (mul_pos (h_pos p.x0) (fac_pos p.y0)).ne']
  linarith only [p.width_eq]

theorem Pair.ratio_flip (p : Pair t v) : ratio t v * ratio v t = 32 := by
  rw [ratio,ratio,div_mul_div_comm,div_eq_iff
    (mul_pos (mul_pos (h_pos p.x0) (fac_pos p.y0)) (mul_pos (h_pos p.y0) (fac_pos p.x0))).ne']
  linarith only [congrArg (fun z => z*fac t*fac v) p.eq]

end FormalResearch.Quantum.Renyi.Lower.Six
