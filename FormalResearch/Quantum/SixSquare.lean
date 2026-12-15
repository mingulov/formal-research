import FormalResearch.Quantum.SixPolarBound

/-!
# The unrestricted sixth-order BSC square

Both inputs can now be noncommuting, mixed, rank-deficient,
and outside the reflected class. The only restriction is a
lower bound on each price, equivalent to a small entropy.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y : ℝ}

theorem Joint.square (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (a : 1/2 ≤ x) (b : x ≤ 1) (c : 1/2 ≤ y) (d : y ≤ 1) :
    r ≤ h (x*y) := by
  have f : Centered (delta (portrait A B) x) x := s.ball a b
  have g : Centered (delta (portrait N E) y) y := t.ball c d
  have v := f.bound g a b c d (s.positive_delta (by linarith)) (t.positive_delta (by linarith))
  rwa [delta_recover _ _ s.norm s.portrait_cost,delta_recover _ _ t.norm t.portrait_cost,
    u.portrait_inner s t] at v

theorem Joint.square_iff (u : Joint A B N E r) (s : Side A B (h x)) (t : Side N E (h y))
    (a : 1/2 ≤ x) (b : x < 1) (c : 1/2 ≤ y) (d : y < 1) :
    r = h (x*y) ↔ Balanced A B x ∧ Balanced N E y := by
  constructor
  · intro eq
    have f : Centered (delta (portrait A B) x) x := s.ball a b.le
    have g : Centered (delta (portrait N E) y) y := t.ball c d.le
    have v := f.saturated g a b c d (s.positive_delta (by linarith))
      (t.positive_delta (by linarith)) (by
        rw [delta_recover _ _ s.norm s.portrait_cost,delta_recover _ _ t.norm t.portrait_cost,
          u.portrait_inner s t,eq])
    obtain ⟨i,j,k,l⟩ := v
    exact ⟨balanced_of_tight s.a s.b s.plus s.minus s.norm (by linarith) s.price
        (sub_eq_zero.mp i).symm (sub_eq_zero.mp j),
      balanced_of_tight t.a t.b t.plus t.minus t.norm (by linarith) t.price
        (sub_eq_zero.mp k).symm (sub_eq_zero.mp l)⟩
  · exact fun ⟨i,j⟩ => u.of_shapes s t i j

theorem square_threshold {p : ℝ} (a : 1 ≤ p) (b : p ≤ 32) :
    1/2 ≤ pick p ↔ 99/8 ≤ p := by
  obtain ⟨i,_,e⟩ := pick_spec a b
  rw [← h_compare (by norm_num) i,e]
  norm_num [h]

theorem Side.recover {p : ℝ} (s : Side A B p) : Side A B (h (pick p)) := by
  rwa [(pick_spec s.range.1 s.range.2).2.2]

theorem Joint.low_square (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : 99/8 ≤ p) (c : 99/8 ≤ q) :
    r ≤ h (pick p*pick q) :=
  u.square s.recover t.recover ((square_threshold s.range.1 s.range.2).mpr a)
    (pick_spec s.range.1 s.range.2).2.1 ((square_threshold t.range.1 t.range.2).mpr c)
    (pick_spec t.range.1 t.range.2).2.1

theorem Joint.low_iff (u : Joint A B N E r) (s : Side A B p) (t : Side N E q)
    (a : 99/8 ≤ p) (b : p < 32) (c : 99/8 ≤ q) (d : q < 32) :
    r = h (pick p*pick q) ↔ Balanced A B (pick p) ∧ Balanced N E (pick q) := by
  have f : ∀ {p : ℝ}, 1 ≤ p → p < 32 → pick p < 1 := by
    intro v i j
    obtain ⟨_,u,k⟩ := pick_spec i j.le
    apply u.lt_of_ne
    intro e
    rw [e] at k
    norm_num [h] at k
    linarith
  exact u.square_iff s.recover t.recover ((square_threshold s.range.1 s.range.2).mpr a)
    (f s.range.1 b) ((square_threshold t.range.1 t.range.2).mpr c) (f t.range.1 d)

end FormalResearch.Quantum.Renyi.Lower.Six
