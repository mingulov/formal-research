import FormalResearch.Quantum.SixHalfDirect

/-!
# The same-half price theorem, both orientations

The high-orientation equality proof uses the direct theorem at
the common midpoint; no double-dual identification is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r : ℝ}

theorem Joint.low_half_exact (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : sqrt 32 ≤ p) (c : sqrt 32 ≤ q) (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = h (pick p*pick q) ↔ p = 32 ∨ q = 32 ∨
      Balanced A B (pick p) ∧ Balanced N E (pick q) ∨
      p = sqrt 32 ∧ q = sqrt 32 ∧ Twin A B N E p q := by
  constructor
  · intro eq
    rcases s.range.2.eq_or_lt with b|b
    · exact Or.inl b
    rcases t.range.2.eq_or_lt with d|d
    · exact Or.inr (Or.inl d)
    have v := u.half_tight s.recover t.recover ((half_threshold s.range.1 s.range.2).mpr a)
      (pick_strict s.range.1 b) ((half_threshold t.range.1 t.range.2).mpr c)
      (pick_strict t.range.1 d) eq
    rw [(pick_spec s.range.1 s.range.2).2.2,(pick_spec t.range.1 t.range.2).2.2] at v
    exact Or.inr (Or.inr v)
  · intro choices
    have m : pick 32 = 1 := by
      have f := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at f
      exact f
    apply le_antisymm (u.low_half s t a c)
    rcases choices with b|d|⟨i,j⟩|⟨rfl,rfl,z⟩
    · rw [b] at e ⊢
      rw [m,one_mul,(pick_spec t.range.1 t.range.2).2.2]
      linarith
    · rw [d] at e ⊢
      rw [m,mul_one,(pick_spec s.range.1 s.range.2).2.2]
      linarith
    · exact (u.of_shapes s t i j).ge
    · exact (u.of_twin_mid s t z).ge

theorem Joint.high_half (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : sqrt 32 ≤ 32/p) (c : sqrt 32 ≤ 32/q) :
    r ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  have g := (u.dual s t).low_half s.dual t.dual a c
  rw [div_le_iff₀ (mul_pos s.pos t.pos)] at g
  linarith

theorem mid_eq (i : 0 < p) : 32/p = sqrt 32 ↔ p = sqrt 32 := by
  rw [div_eq_iff i.ne']
  constructor
  · intro h
    apply mul_left_cancel₀ mid_pos.ne'
    rw [← h,← sq,sq_sqrt (by norm_num)]
  · rintro rfl
    rw [← sq,sq_sqrt (by norm_num)]

theorem Joint.high_half_exact (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : sqrt 32 ≤ 32/p) (c : sqrt 32 ≤ 32/q) (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    r = p*q*h (pick (32/p)*pick (32/q))/32 ↔ p = 1 ∨ q = 1 ∨
      Twin A B N E p q ∨
      p = sqrt 32 ∧ q = sqrt 32 ∧ Balanced A B (pick p) ∧ Balanced N E (pick q) := by
  by_cases z : p = sqrt 32 ∧ q = sqrt 32
  · obtain ⟨rfl,rfl⟩ := z
    have m := u.low_half_exact s t le_rfl le_rfl e
    have g : sqrt (32:ℝ) ≠ 32 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 32)]
    have f : sqrt (32:ℝ) ≠ 1 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 32)]
    simp only [g,false_or,eq_self,true_and] at m
    rw [mid_div,← sq,sq_sqrt (by norm_num),show ∀ x : ℝ, 32*x/32 = x by intro x; ring,m]
    simp only [f,false_or,eq_self,true_and,or_comm]
  have g := (u.dual s t).low_half_exact s.dual t.dual a c (dual_endpoint s.pos t.pos e)
  have f : ∀ {p : ℝ}, 0 < p → (32/p = 32 ↔ p = 1) := by
    intro w i
    rw [div_eq_iff i.ne']
    constructor <;> intro k <;> linarith
  rw [f s.pos,f t.pos,mid_eq s.pos,mid_eq t.pos,div_eq_iff (mul_pos s.pos t.pos).ne'] at g
  have j : ∀ X : Prop, ¬ (p = sqrt 32 ∧ q = sqrt 32 ∧ X) :=
    fun _ h => z ⟨h.1,h.2.1⟩
  simp only [j,or_false] at g ⊢
  unfold Twin
  rw [← g,eq_div_iff (by norm_num : (32:ℝ) ≠ 0)]
  constructor <;> intro k <;> linarith

end FormalResearch.Quantum.Renyi.Lower.Six
