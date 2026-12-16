import FormalResearch.Discrete.FiveSpectrum

/-!
An explicit ternary check of exact additive degree four. It misses
234 unordered six-returns over the 81-element field. This is an
upper bound for the genuine quartic problem, not a lower bound.
-/
namespace FormalResearch.Discrete.FiveWitness
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum

private theorem combine {n : Nat} {f g : K → F} (hf : Vanishes n f)
    (hg : Vanishes n g) (v : K) (a : F) :
    Vanishes n (fun x => f (x+v) * a + g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    dsimp only
    rw [hf _,hg x]
    grind
  | succ n ih =>
    intro h
    have e : diff h (fun x => f (x+v) * a + g x) =
        (fun x => diff h f (x+v) * a + diff h g x) := by
      funext x
      unfold diff
      dsimp only
      rw [show x+h+v=x+v+h by grind]
      grind
    rw [e]
    exact ih (hf h) (hg h)

/-- Attach an affine factor without a polynomial-basis hypothesis. -/
theorem affine_step {n : Nat} {f g p : K → F} (hf : Vanishes n f)
    (hg : Vanishes (n+1) g) (q : K → F) (hp : ∀ x y, p (x+y) = p x + q y) :
    Vanishes (n+1) (fun x => f x * p x + g x) := by
  induction n generalizing f g with
  | zero =>
    have e : (fun x => f x * p x + g x) = g := by
      funext x
      rw [hf x]
      grind
    rw [e]
    exact hg
  | succ n ih =>
    intro h
    have e : diff h (fun x => f x * p x + g x) =
        (fun x => diff h f x * p x + (f (x+h) * q h + diff h g x)) := by
      funext x
      unfold diff
      dsimp only
      rw [hp]
      grind
    rw [e]
    exact ih (hf h) (combine hf (hg h) h (q h))

-- With coordinates a,b,c,d,e, the check is c·left + right.
-- Here e is the dependent fifth coordinate, not an extra variable.
def left : Cubic :=
  CAdd (CAdd (CSub (term i2 i3 i3) (CAdd (term i0 i2 i3) (term i0 i3 i3)))
    (CSub (term i0 i1 c) (term i4 c c))) (CAdd (term i3 i4 c) (term i1 i1 c))
def right : Cubic := CAdd (term i0 i0 i4) (term i0 i1 i4)
def witness (x : K) := left.run x * x.vec.2.2.1 + right.run x

theorem degree : AdditiveDegree 4 witness := by
  have hr : Vanishes 5 right.run := by
    have e : (fun x => right.run x * (1:F) + 0) = right.run := by funext x; grind
    rw [← e]
    exact affine_step (n := 4) (p := fun _ => 1) right.degree
      (by intro _ _ _ _ _ _; rfl) (fun _ => 0) (by intro _ _; rfl)
  exact affine_step (n := 4) (p := fun x => x.vec.2.2.1)
    left.degree hr (fun x => x.vec.2.2.1) (by intro _ _; rfl)

-- The packed value table is a certificate checked here at all 81
-- points. Its purpose is to avoid evaluating the same quartic repeatedly.
private def tab (v : V) : F :=
  let n := 27*v.1.val + 9*v.2.1.val + 3*v.2.2.1.val + v.2.2.2.val
  ⟨(168042979848251787605262241299287391483 / 3^n)%3, Nat.mod_lt _ (by decide)⟩

private theorem tab_ok : coordinates witness = tab := by
  funext v
  exact (by decide +kernel : ∀ a b d e : F, coordinates witness (a,b,d,e) = tab (a,b,d,e))
    v.1 v.2.1 v.2.2.1 v.2.2.2

theorem count : missed witness = 234 := by
  rw [missed_total,tab_ok]
  decide +kernel

theorem genuine : ¬ AdditiveDegree 3 witness := by
  intro h
  have e := (gap h (by rw [count]; decide)).1
  rw [count] at e
  contradiction

theorem exact_degree_example :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∃ f : K → F, AdditiveDegree 4 f ∧ ¬ AdditiveDegree 3 f ∧ missed f = 234) := by
  obtain ⟨l,d,t,_⟩ := exact_spectra
  exact ⟨l,d,t,witness,degree,genuine,count⟩

end FormalResearch.Discrete.FiveWitness
