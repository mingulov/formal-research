import FormalResearch.Discrete.PackedTowerLower

/-!
# Full and doubled checks gain only two degrees per lift
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {l b t d : ℕ}

theorem tower_power (h : 1≤l) (a : ℕ) (c : t=1 ∨ t=2)
    (p : Grade d (fun x : K => x^(t*(3*l-1)))) :
    Grade (2*a+d) (fun x : K => x^(t*(3*(3^a*l)-1))) := by
  have v : Grade 1 (fun x : K => x) := grade_linear (by intros;rfl)
  have z : Grade 1 (fun x : K => x^3) := grade_linear (fun x y => add_pow_char x y 3)
  have j : Grade 2 (fun x : K => x^(2*t)) := by
    rcases c with rfl|rfl
    · simpa [sq] using grade_mul v v
    · convert grade_mul z v using 1
      funext x
      change x^4=x^3*x
      ring
  induction a with
  | zero => simpa using p
  | succ a ih =>
    let e := t*(3*(3^a*l)-1)
    have w := grade_push ih (fun x : K => x^3) (fun x y => sub_pow_char x y)
    have k := grade_mul w j
    have g : 0<3^a*l := by positivity
    have r : t*(3*(3^(a+1)*l)-1)=e*3+2*t := by
      unfold e
      rw [pow_succ',mul_assoc 3 (3^a)]
      rcases c with rfl|rfl <;> omega
    rw [show 2*(a+1)+d=2*a+d+2 by omega,r]
    simp only [pow_add,pow_mul _ e]
    exact k

theorem tower_twice_grade (j : ℕ) (h : 1≤l) (q : 2*(3*l-1)=3^j+1) (a : ℕ) :
    Grade (2*a+2) (fun x : K => x^(2*(3*(3^a*l)-1))) := by
  apply tower_power h a (Or.inr rfl)
  rw [q]
  have v : Grade 1 (fun x : K => x) := grade_linear (by intros;rfl)
  have z : Grade 1 (fun x : K => x^(3^j)) := grade_linear (fun x y => add_pow_char_pow x y 3 j)
  simp only [pow_succ _ (3^j)]
  exact grade_mul z v

theorem tower_four_grade (a : ℕ) :
    Grade (2*a+3) (fun x : K => x^(3*(3^a*4)-1)) := by
  have v : Grade 1 (fun x : K => x) := grade_linear (by intros;rfl)
  have z : Grade 1 (fun x : K => x^9) := grade_linear (fun x y => add_pow_char_pow x y 3 2)
  have w : Grade 3 (fun x : K => x^(1*(3*4-1))) := by
    convert grade_mul (grade_mul v v) z using 1
    funext x
    change x^11=x*x*x^9
    ring
  simpa only [one_mul] using tower_power (by decide : 1≤4) a (Or.inl rfl) w

end FormalResearch.Discrete.Tight.Packed
