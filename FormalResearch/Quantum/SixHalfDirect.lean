import FormalResearch.Quantum.SixHalfCenter

/-!
# The unrestricted direct half

On the interior, equality forces a classical input unless both
entropies are exactly at the midpoint. The one-input rigidity proof
then determines the second input as well.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y : ℝ}

theorem Joint.half (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (a : midpoint ≤ x) (b : x ≤ 1) (c : midpoint ≤ y) (d : y ≤ 1) :
    r ≤ h (x*y) := by
  have f := (s.sector (middle.pos.le.trans a)).bound (t.sector (middle.pos.le.trans c)) a b c d
  rwa [delta_recover _ _ s.norm s.portrait_cost,delta_recover _ _ t.norm t.portrait_cost,
    u.portrait_inner s t] at f

theorem Joint.half_tight (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (a : midpoint ≤ x) (b : x < 1) (c : midpoint ≤ y) (d : y < 1) (e : r = h (x*y)) :
    Balanced A B x ∧ Balanced N E y ∨
    h x = sqrt 32 ∧ h y = sqrt 32 ∧ Twin A B N E (h x) (h y) := by
  have i := middle.pos.trans_le a
  have j := middle.pos.trans_le c
  have m := s.sector i.le
  have n := t.sector j.le
  obtain ⟨f,g⟩ := m.tight n a b c d (by
    rw [delta_recover _ _ s.norm s.portrait_cost,delta_recover _ _ t.norm t.portrait_cost,
      u.portrait_inner s t,e])
  have k := u.tight s t (x:=x) (y:=y)
  rcases a.eq_or_lt with l|l
  · rcases c.eq_or_lt with o|o
    · subst x
      subst y
      rcases s.center_comm f with v|v
      · exact Or.inl (k (.inl v) i b j d rfl rfl e)
      refine Or.inr ⟨midpoint_root,midpoint_root,?_⟩
      rw [midpoint_root] at s t v ⊢
      exact u.twin_mid s t v e
    · exact Or.inl (k (.inl (s.balanced_b i (m.strict a b o f)).1) i b j d rfl rfl e)
  · exact Or.inl (k (.inr (t.balanced_b j (n.strict c d l g)).1) i b j d rfl rfl e)

theorem half_threshold (a : 1 ≤ p) (b : p ≤ 32) :
    midpoint ≤ pick p ↔ sqrt 32 ≤ p := by
  obtain ⟨i,_,e⟩ := pick_spec a b
  rw [← h_compare middle.pos.le i,midpoint_root,e]

theorem pick_strict (a : 1 ≤ p) (b : p < 32) : pick p < 1 := by
  obtain ⟨_,u,k⟩ := pick_spec a b.le
  apply u.lt_of_ne
  intro e
  rw [e] at k
  norm_num [h] at k
  linarith

theorem Joint.low_half (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : sqrt 32 ≤ p) (c : sqrt 32 ≤ q) :
    r ≤ h (pick p*pick q) :=
  u.half s.recover t.recover ((half_threshold s.range.1 s.range.2).mpr a)
    (pick_spec s.range.1 s.range.2).2.1 ((half_threshold t.range.1 t.range.2).mpr c)
    (pick_spec t.range.1 t.range.2).2.1

end FormalResearch.Quantum.Renyi.Lower.Six
