import FormalResearch.Quantum.SixSquare

/-!
# Both unrestricted squares, including all endpoint equalities

Reflect both inputs jointly. On either square the lower bound is
sharp, with only the two expected matrix tests besides endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r : ℝ}

theorem Joint.low_exact (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : 99/8 ≤ p) (c : 99/8 ≤ q) (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = h (pick p*pick q) ↔ p = 32 ∨ q = 32 ∨
      Balanced A B (pick p) ∧ Balanced N E (pick q) := by
  constructor
  · intro eq
    rcases s.range.2.eq_or_lt with b|b
    · exact Or.inl b
    rcases t.range.2.eq_or_lt with d|d
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr ((u.low_iff s t a b c d).mp eq))
  · intro choices
    have m : pick 32 = 1 := by
      have f := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at f
      exact f
    apply le_antisymm (u.low_square s t a c)
    rcases choices with b|d|⟨i,j⟩
    · rw [b] at e ⊢
      rw [m,one_mul,(pick_spec t.range.1 t.range.2).2.2]
      linarith
    · rw [d] at e ⊢
      rw [m,mul_one,(pick_spec s.range.1 s.range.2).2.2]
      linarith
    · exact (u.of_shapes s t i j).ge

theorem Joint.high_square (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : 99/8 ≤ 32/p) (c : 99/8 ≤ 32/q) :
    r ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  have g := (u.dual s t).low_square s.dual t.dual a c
  rw [div_le_iff₀ (mul_pos s.pos t.pos)] at g
  linarith

theorem Joint.high_exact (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : 99/8 ≤ 32/p) (c : 99/8 ≤ 32/q) (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = p*q*h (pick (32/p)*pick (32/q))/32 ↔ p = 1 ∨ q = 1 ∨
      Balanced (dualA A B p) (dualB A B p) (pick (32/p)) ∧
        Balanced (dualA N E q) (dualB N E q) (pick (32/q)) := by
  have g := (u.dual s t).low_exact s.dual t.dual a c (dual_endpoint s.pos t.pos e)
  have f : ∀ {p : ℝ}, 0 < p → (32/p = 32 ↔ p = 1) := by
    intro w i
    rw [div_eq_iff i.ne']
    constructor <;> intro k <;> linarith
  rw [f s.pos,f t.pos,div_eq_iff (mul_pos s.pos t.pos).ne'] at g
  rw [← g,eq_div_iff (by norm_num : (32:ℝ) ≠ 0)]
  constructor <;> intro k <;> linarith

def ceiling := evalH (99/8)

theorem ceiling_value : ceiling = log (256/99)/5 := by
  rw [ceiling,evalH,show (99/8:ℝ)/32 = (256/99 : ℝ)⁻¹ by norm_num,Real.log_inv]
  ring

theorem ceiling_small : 2*ceiling < log 2 := by
  have g : 0 < (99/8:ℝ) := by positivity
  have k : evalH (99/8* (99/8)/32) < evalH 1 := by
    apply lt_of_le_of_ne
    · rw [eval_order (by positivity) (by norm_num)]
      norm_num
    · rw [Ne,eval_eq (by positivity) (by norm_num)]
      norm_num
  rw [eval_one,eval_mul g g] at k
  unfold ceiling
  linarith

theorem ceiling_iff (i : 0 < p) : evalH p ≤ ceiling ↔ 99/8 ≤ p :=
  eval_order i (by norm_num)

theorem reflected_ceiling_iff (i : 0 < p) : log 2-ceiling ≤ evalH p ↔ 99/8 ≤ 32/p := by
  rw [← ceiling_iff (by positivity),eval_dual i]
  constructor <;> intro e <;> linarith

end FormalResearch.Quantum.Renyi.Lower.Six
