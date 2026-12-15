import FormalResearch.Quantum.SixCritical

/-!
# Exact price faces at order six

At the seam, the two types coexist. This avoids any assumption that reflection on matrices is an involution.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r : ℝ}

theorem Joint.direct_iff (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) (c : 32 ≤ p*q)
    (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = h (pick p*pick q) ↔ p = 32 ∨ q = 32 ∨
      Balanced A B (pick p) ∧ Balanced N E (pick q) ∨ p*q=32 ∧ Twin A B N E p q := by
  constructor
  · intro j
    rcases s.range.2.eq_or_lt with a|a
    · exact Or.inl a
    rcases t.range.2.eq_or_lt with b|b
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (u.direct_types s t c a b j))
  · intro choices
    have m : pick 32 = 1 := by
      have f := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at f
      exact f
    apply le_antisymm (triangle_certificate.direct s t u c)
    rcases choices with d|d|⟨i,j⟩|⟨d,i,j⟩
    · rw [d] at e ⊢
      rw [m,one_mul,(pick_spec t.range.1 t.range.2).2.2]
      linarith
    · rw [d] at e ⊢
      rw [m,mul_one,(pick_spec s.range.1 s.range.2).2.2]
      linarith
    · exact (u.of_shapes s t i j).ge
    · have f := (u.dual s t).of_shapes s.dual t.dual i j
      obtain ⟨l,g⟩ := seam_pick s.pos t.pos d
      rw [seam_joint d,l,g,mul_comm] at f
      exact f.ge

theorem turn_full (a : 0 < p) : 32/p = 32 ↔ p = 1 := by
  rw [div_eq_iff a.ne']
  constructor <;> intro k <;> linarith

theorem Joint.reverse_iff (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (c : p*q ≤ 32) (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = p*q*h (pick (32/p)*pick (32/q))/32 ↔ p = 1 ∨ q = 1 ∨
      Twin A B N E p q ∨ p*q=32 ∧ Balanced A B (pick p) ∧ Balanced N E (pick q) := by
  rcases c.eq_or_lt with d|d
  · have g := u.direct_iff s t d.ge e
    obtain ⟨l,k⟩ := seam_pick s.pos t.pos d
    have q1 : q=32 ↔ p=1 := by rw [← l,turn_full s.pos]
    have p1 : p=32 ↔ q=1 := by rw [← k,turn_full t.pos]
    have f : p*q*h (pick (32/p)*pick (32/q))/32 = h (pick p*pick q) := by
      rw [l,k,d,mul_comm (pick q)]
      ring
    rw [f,g,p1,q1]
    tauto
  have z : 32 < (32/p)*(32/q) := by
    rw [div_mul_div_comm,lt_div_iff₀ (mul_pos s.pos t.pos)]
    linarith
  have f := (u.dual s t).direct_iff s.dual t.dual z.le (dual_endpoint s.pos t.pos e)
  rw [turn_full s.pos,turn_full t.pos,div_eq_iff (mul_pos s.pos t.pos).ne'] at f
  simp only [z.ne',d.ne,false_and,or_false] at f ⊢
  unfold Twin
  rw [← f,eq_div_iff (by norm_num : (32:ℝ) ≠ 0)]
  constructor <;> intro k <;> linarith


end FormalResearch.Quantum.Renyi.Lower.Six
