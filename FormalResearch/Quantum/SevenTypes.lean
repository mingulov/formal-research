import FormalResearch.Quantum.SevenCritical

/-!
# Necessity of the two sharp profiles

The imaginary coordinates are charged in both orientations. Equality
forces both profiles onto one curve, not a phase cancellation.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y v k : ℝ}

def Direct (A B : Sq ι) (p : ℝ) := delta (portrait A B) (pick p) = origin

def Twin (A B : Sq ι) (p : ℝ) :=
  Direct (dualA A B p) (dualB A B p) (64/p)

theorem Offset.scaled_zero (X : Offset) (a : 0 < p) :
    X.scaled p = origin ↔ X = origin := by
  cases X
  simp [scaled,origin,a.ne']

theorem Side.reflection_zero (a : Side A B (h x)) (u : Pair x v) :
    reflect (delta (portrait A B) x) x v = origin ↔ Twin A B (h x) := by
  rw [← u.reflect _ (portrait A B).i,delta_recover _ _ a.norm a.portrait_cost,
    Offset.scaled_zero _ (h_pos u.x0),Twin,Direct,a.normalized_walsh,← u.dual,pick_h u.y0 u.y1]

theorem Joint.ordered_type (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (p : Pair x v) (q : Pair k y) (cut : 64 ≤ h x*h y) (i : y ≤ x)
    (g : 0 < y) (b : x < 1) (d : y < 1) (e : r = h (x*y)) :
    Direct A B (h x) ∧ Direct N E (h y) ∨ h x*h y=64 ∧ Twin A B (h x) ∧ Twin N E (h y) := by
  have f : k ≤ x := (h_compare q.x0 p.x0).mp
    (le_of_mul_le_mul_right (q.eq.le.trans cut) (h_pos q.y0))
  have j : 3/13 ≤ x := by
    have m := (h_compare q.y0 p.x0).mpr i
    have c : 8 ≤ h x := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h (h_pos q.y0)]
    exact (h_compare (by norm_num) p.x0).mp ((by norm_num [h] : h (3/13) ≤ 8).trans c)
  have a₁ := s.window p
  have a₂ := t.window q.flip
  obtain ⟨c₁,h₁⟩ := a₁.both p
  obtain ⟨c₂,h₂⟩ := a₂.both q.flip
  have z : (spread (delta (portrait A B) x) x (portrait A B).i).inner
      (spread (delta (portrait N E) y) y (portrait N E).i) = h (x*y) := by
    rw [delta_recover _ _ s.norm s.portrait_cost,delta_recover _ _ t.norm t.portrait_cost,
      u.portrait_inner s t,e]
  rcases (makeLens p q j f b).equality a₁.forward.1 a₂.forward.1 c₁ c₂
    a₁.forward.2 a₂.forward.2 h₁ h₂ (mul_pos (g.trans_le i) (sub_pos.mpr b))
    (mul_pos g (sub_pos.mpr d)) f z with l|⟨h₃,l,w⟩
  · left
    rw [Direct,Direct,pick_h p.x0 p.x1,pick_h q.y0 q.y1]
    exact l
  · right
    change x=k at h₃
    exact ⟨by rw [h₃,q.eq],(s.reflection_zero p).mp l,(t.reflection_zero q.flip).mp w⟩

theorem pick_strict (a : 1 ≤ p) (b : p < 64) : pick p < 1 := by
  obtain ⟨_,i,f⟩ := pick_spec a b.le
  apply i.lt_of_ne
  intro j
  rw [j] at f
  norm_num [h] at f
  linarith

theorem pick_positive (e : 1 < p) (b : p ≤ 64) : 0 < pick p := by
  obtain ⟨i,_,f⟩ := pick_spec e.le b
  apply i.lt_of_ne
  intro j
  rw [← j] at f
  norm_num [h] at f
  linarith

theorem active (a : 0 < p) (b : q < 64) (c : 64 ≤ p*q) : 1 < p := by
  nlinarith only [c,mul_lt_mul_of_pos_left b a]

theorem Joint.types (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) (c : 64 ≤ p*q)
    (a : p < 64) (b : q < 64) (e : r = h (pick p*pick q)) : 
    Direct A B p ∧ Direct N E q ∨ p*q=64 ∧ Twin A B p ∧ Twin N E q := by
  have f := (pick_spec s.range.1 s.range.2).2.2
  have g := (pick_spec t.range.1 t.range.2).2.2
  have l := pick_positive (active s.pos b c) a.le
  have j := pick_positive (active t.pos a (by rwa [mul_comm])) b.le
  have i := pick_strict s.range.1 a
  have k := pick_strict t.range.1 b
  have m := dual_parameters s.range.1 a.le
  have n := dual_parameters t.range.1 b.le
  rw [← f,← g]
  rcases le_total (pick q) (pick p) with d|d
  · exact u.ordered_type s.recover t.recover m n.flip (by rwa [f,g]) d j i k e
  · have z := (u.swap s t).ordered_type t.recover s.recover n m.flip (by rwa [f,g,mul_comm]) d l k i
      (by rwa [mul_comm])

    rw [mul_comm] at z
    exact z.imp And.symm (fun g => ⟨g.1,g.2.symm⟩)


end FormalResearch.Quantum.Renyi.Lower.Seven
