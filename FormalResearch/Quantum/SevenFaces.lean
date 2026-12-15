import FormalResearch.Quantum.SevenTypes

/-!
# Exact price faces at order seven

Both directions can be attained on the seam. The strict reverse
branch follows from direct necessity for the doubled input.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y v k : ℝ}

theorem seam_pick (g : 0 < p) (h : 0 < q) (e : p*q = 64) :
    64/p = q ∧ 64/q = p :=
  ⟨(div_eq_iff g.ne').mpr (by rw [mul_comm,e]),(div_eq_iff h.ne').mpr e.symm⟩

theorem seam_joint (e : p*q = 64) (r : ℝ) : 64*r/(p*q) = r := by rw [e]; ring

theorem Side.on_curve (s : Side A B p) (e : Direct A B p) :
    portrait A B = spread origin (pick p) 0 := by
  have f := delta_recover (portrait A B) (pick p) s.norm
    (s.portrait_cost.trans (pick_spec s.range.1 s.range.2).2.2.symm)
  have z := s.phase (pick p)
  unfold Direct at e
  rw [e] at z f
  have g : (portrait A B).i = 0 := abs_eq_zero.mp (by
    simp only [origin] at z
    change |sI A B| = 0
    linarith [abs_nonneg (sI A B)])
  rwa [g,eq_comm] at f

theorem Joint.of_shapes (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : Direct A B p) (b : Direct N E q) : r = h (pick p*pick q) := by
  rw [← u.portrait_inner s t,s.on_curve a,t.on_curve b]
  symm
  apply sub_eq_zero.mp
  rw [spread_inner]
  simp [tax,origin,score]

theorem Joint.direct_iff (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) (c : 64 ≤ p*q) :
    r = h (pick p*pick q) ↔ p = 64 ∨ q = 64 ∨
      Direct A B p ∧ Direct N E q ∨ p*q=64 ∧ Twin A B p ∧ Twin N E q := by
  constructor
  · intro j
    rcases s.range.2.eq_or_lt with a|a
    · exact Or.inl a
    rcases t.range.2.eq_or_lt with b|b
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (u.types s t c a b j))
  · intro choices
    have m : pick 64 = 1 := by
      have f := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at f
      exact f
    rcases choices with d|d|⟨i,j⟩|⟨d,i,j⟩
    · subst p
      rw [m]
      exact u.one (by norm_num [h]; exact s) t.recover
    · subst q
      rw [m,mul_comm]
      exact (u.swap s t).one (by norm_num [h]; exact t) s.recover
    · exact u.of_shapes s t i j
    · have f := (u.dual s t).of_shapes s.dual t.dual i j
      obtain ⟨l,g⟩ := seam_pick s.pos t.pos d
      rw [seam_joint d,l,g,mul_comm] at f
      exact f

theorem turn_full (a : 0 < p) : 64/p = 64 ↔ p = 1 := by
  rw [div_eq_iff a.ne']
  constructor <;> intro k <;> linarith

theorem Joint.reverse_iff (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (c : p*q ≤ 64) :
    r = p*q*h (pick (64/p)*pick (64/q))/64 ↔ p = 1 ∨ q = 1 ∨
      Twin A B p ∧ Twin N E q ∨ p*q=64 ∧ Direct A B p ∧ Direct N E q := by
  rcases c.eq_or_lt with d|d
  · have g := u.direct_iff s t d.ge
    obtain ⟨l,k⟩ := seam_pick s.pos t.pos d
    have q1 : q=64 ↔ p=1 := by rw [← l,turn_full s.pos]
    have p1 : p=64 ↔ q=1 := by rw [← k,turn_full t.pos]
    have f : p*q*h (pick (64/p)*pick (64/q))/64 = h (pick p*pick q) := by
      rw [l,k,d,mul_comm (pick q)]
      ring
    rw [f,g,p1,q1]
    tauto
  have z : 64 < (64/p)*(64/q) := by
    rw [div_mul_div_comm,lt_div_iff₀ (mul_pos s.pos t.pos)]
    linarith
  have f := (u.dual s t).direct_iff s.dual t.dual z.le
  rw [turn_full s.pos,turn_full t.pos,div_eq_iff (mul_pos s.pos t.pos).ne'] at f
  simp only [z.ne',d.ne,false_and,or_false] at f ⊢
  unfold Twin
  rw [← f,eq_div_iff (by norm_num : (64:ℝ) ≠ 0)]
  constructor <;> intro k <;> linarith



end FormalResearch.Quantum.Renyi.Lower.Seven

