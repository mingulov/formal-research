import FormalResearch.Discrete.PackedStripSplit

/-!
# A transverse quadratic coordinate that vanishes over the center
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] (e : F →+* K) (U : K →+ F)
  (s : ℕ)

def stripTwist (z : K) := e (U z)^(3^s)*(z-e (U z))

theorem strip_twist_grade [CharP K 3] : Grade 2 (stripTwist e U s) := by
  have v : Grade 1 (fun z => e (U z)^(3^s)) := grade_linear (by
    intro x y;rw [map_add,map_add,add_pow_char_pow _ _ 3 s])
  have d : Grade 1 (fun z => z-e (U z)) := grade_linear (by
    intro x y;rw [map_add,map_add];abel)
  exact grade_mul v d

theorem strip_twist_mul (p : ∀ a z, U (e a*z)=a*U z) (a : F) (z : K) :
    stripTwist e U s (z*e a)=stripTwist e U s z * e (a^(3^s+1)) := by
  rw [mul_comm z,stripTwist,p,map_mul,mul_pow,stripTwist,map_pow,pow_succ (e a)]
  ring

theorem strip_twist_onto (q : ∀ a, U (e a)=a) (p : ∀ a z, U (e a*z)=a*U z)
    {w : K} (u : U w=0) {a : F} (b : a≠0) :
    ∃ z, U z=a ∧ stripTwist e U s z=w := by
  let z := e a+e ((a^(3^s))⁻¹)*w
  have d : U z=a := by unfold z;rw [map_add,q,p,u,mul_zero,add_zero]
  refine ⟨z,d,?_⟩
  have t : e a≠0 := (map_ne_zero_iff e e.injective).mpr b
  rw [stripTwist,d]
  unfold z
  rw [add_sub_cancel_left,map_inv₀,map_pow,mul_inv_cancel_left₀ (pow_ne_zero _ t)]

theorem strip_twist_zero {z : K} (u : U z=0) : stripTwist e U s z=0 := by
  rw [stripTwist,u,map_zero,zero_pow (by positivity : (3:ℕ)^s≠0),zero_mul]

end FormalResearch.Discrete.Tight.Packed
