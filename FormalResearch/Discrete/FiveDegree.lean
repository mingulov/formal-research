import FormalResearch.Discrete.FiveBlocks

/-!
The degree predicate can equivalently be stated by arbitrary iterated
additive differences, without a polynomial representation as an input.
The reverse implication uses ternary Newton interpolation in each
of the four free coordinates.
-/
namespace FormalResearch.Discrete.FiveDegree
open FiveCycle FiveField FiveReturns FiveBlocks

def diff (h : K) (f : K → F) : K → F := fun x => f (x+h) - f x

def Vanishes : Nat → (K → F) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∀ h, Vanishes n (diff h f)

def AdditiveDegree (d : Nat) (f : K → F) := Vanishes (d+1) f

private theorem mono {n : Nat} {f : K → F} (h : Vanishes n f) :
    Vanishes (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro y x
    change ∀ x, f x = 0 at h
    unfold diff
    rw [h,h]
    decide
  | succ n ih =>
    intro y
    exact ih (h y)

private theorem plus_vanish {n : Nat} {f g : K → F}
    (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    change f x + g x = 0
    rw [hf x, hg x]
    decide
  | succ n ih =>
    intro h
    have e : diff h (fun x => f x + g x) =
        (fun x => diff h f x + diff h g x) := by
      funext x
      unfold diff
      grind
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale_vanish {n : Nat} {f : K → F}
    (hf : Vanishes n f) (a : F) :
    Vanishes n (fun x => a * f x) := by
  induction n generalizing f with
  | zero =>
    intro x
    change a * f x = 0
    rw [hf x]
    grind
  | succ n ih =>
    intro h
    have e : diff h (fun x => a * f x) = (fun x => a * diff h f x) := by
      funext x
      unfold diff
      grind
    rw [e]
    exact ih (hf h)

private theorem shift_vanish {n : Nat} {f : K → F} (hf : Vanishes n f) (y : K) :
    Vanishes n (fun x => f (x+y)) := by
  induction n generalizing f with
  | zero => exact fun x => hf (x+y)
  | succ n ih =>
    intro h
    have e : diff h (fun x => f (x+y)) = (fun x => diff h f (x+y)) := by
      funext x
      unfold diff
      dsimp only
      rw [show x+h+y=x+y+h by grind]
    rw [e]
    exact ih (hf h)

private theorem affine (i : I) (x y : K) :
    entry i (x+y).vec = entry i x.vec + offset i y.vec := by
  have casesI : ∀ i : I, i=i0 ∨ i=i1 ∨ i=i2 ∨ i=i3 ∨ i=i4 ∨ i=c := by decide
  rcases casesI i with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rfl
  change -(x.vec.1+y.vec.1+(x.vec.2.1+y.vec.2.1)+
    (x.vec.2.2.1+y.vec.2.2.1)+(x.vec.2.2.2+y.vec.2.2.2)) =
    last x.vec + last y.vec
  unfold last
  grind

private theorem factor {n : Nat} {f : K → F} (hf : Vanishes n f) (i : I) :
    Vanishes (n+1) (fun x => f x * entry i x.vec) := by
  induction n generalizing f with
  | zero =>
    intro h x
    unfold diff
    dsimp only
    rw [hf _,hf _]
    grind
  | succ n ih =>
    intro h
    have e : diff h (fun x => f x * entry i x.vec) =
        (fun x => diff h f x * entry i x.vec + offset i h.vec * f (x+h)) := by
      funext x
      unfold diff
      dsimp only
      rw [affine]
      grind
    rw [e]
    exact plus_vanish (ih (hf h)) (scale_vanish (shift_vanish hf h) _)

def asField (f : Check) := fun x : K => f x.vec

theorem differences {b : Bool} {f : Check} (hf : Poly b f) :
    Vanishes (if b then 4 else 3) (asField f) := by
  induction hf with
  | base i j k ok =>
    have one : Vanishes 1 (fun _ => (1 : F)) := by intro h x; rfl
    have h : Vanishes 3 (fun x => entry i x.vec * entry j x.vec) := by
      have t := factor (factor one i) j
      simp only [Lean.Grind.Semiring.one_mul] at t
      exact t
    cases b
    · have e : k = c := ok.resolve_left (by decide)
      rw [e]
      have eq : asField (atom i j c) = (fun x => entry i x.vec * entry j x.vec) := by
        funext x
        exact Lean.Grind.Semiring.mul_one _
      rw [eq]
      exact h
    · exact factor h k
  | add _ _ a b' => exact plus_vanish a b'
  | scale a _ t => exact scale_vanish t a
  | eqv _ e t =>
    rw [← funext e]
    exact t

/-- A multiplier m has budget n when any product with fewer than n
further coordinate factors belongs to the requested span. -/
private def Budget (b : Bool) : Nat → Check → Prop
  | 0, _ => True
  | n+1, w => Poly b w ∧ ∀ i, Budget b n (fun x => w x * entry i x)

private theorem budget (b : Bool) :
    Budget b (if b then 4 else 3) (fun _ => (1 : F)) := by
  have t : Poly b (fun _ => (1 : F)) := .base c c c (Or.inr rfl)
  have l (i : I) : Poly b (fun x => 1 * entry i x) :=
    .eqv (.base c i c (Or.inr rfl)) (fun _ => Lean.Grind.Semiring.mul_one _)
  have q (i j : I) : Poly b (fun x => 1 * entry i x * entry j x) := by
    simp only [Lean.Grind.Semiring.one_mul]
    exact .eqv (.base i j c (Or.inr rfl)) (fun _ => Lean.Grind.Semiring.mul_one _)
  cases b
  · exact ⟨t,fun i => ⟨l i,fun j => ⟨q i j,fun _ => trivial⟩⟩⟩
  · refine ⟨t,fun i => ⟨l i,fun j => ⟨q i j,fun k => ⟨?_,fun _ => trivial⟩⟩⟩⟩
    simp only [Lean.Grind.Semiring.one_mul]
    exact .base i j k (Or.inl rfl)

private def step (g : V → K) (i : I) (u : K) : V → K := fun x =>
  if entry i x = z then g x else if entry i x = o then g x+u else g x+u+u

private theorem interpolate : ∀ a b c t w : F,
    w*a + (w*t*(b-a) + (w*t*(c-b-(b-a)) + (-1)*(w*t*t*(c-b-(b-a))))) =
      w*(if t=z then a else if t=o then b else c) := by decide

private def PreservesBudget (b : Bool) (g : V → K) : Prop :=
  ∀ (n : Nat) (f : K → F) (w : Check), Vanishes n f → Budget b n w →
    Poly b (fun x => w x * f (g x))

private theorem origin (b : Bool) : PreservesBudget b (fun _ => 0) := by
  intro n f w hf hw
  cases n with
  | zero =>
    exact .eqv (.scale 0 (.base c c c (Or.inr rfl))) (fun x => by rw [hf 0]; grind)
  | succ n => exact .eqv (.scale (f 0) hw.1) (fun _ => by grind)

private theorem advance {b : Bool} {g : V → K} (a : PreservesBudget b g)
    (i : I) (u : K) : PreservesBudget b (step g i u) := by
  intro n f w hf hw
  have p := a n f w hf hw
  cases n with
  | zero => exact .eqv p (fun x => by rw [hf _, hf _])
  | succ n =>
    have d := a n (diff u f) _ (hf u) (hw.2 i)
    have d' := a n (diff u (diff u f)) _ ((mono (hf u)) u) (hw.2 i)
    have q : Poly b (fun x => w x * entry i x * entry i x * diff u (diff u f) (g x)) := by
      cases n with
      | zero =>
        exact .eqv d (fun x => by rw [hf u (g x), show diff u (diff u f) (g x) = 0 from
          (mono (hf u)) u (g x)]; grind)
      | succ n => exact a n _ _ (hf u u) ((hw.2 i).2 i)
    refine .eqv (.add p (.add d (.add d' (.scale (-1) q)))) ?_
    intro x
    unfold step diff
    rw [interpolate]
    split <;> first | rfl | split <;> rfl

private def build : V → K :=
  step (step (step (step (fun _ => 0)
    i0 ⟨(o,z,z,z)⟩) i1 ⟨(z,o,z,z)⟩) i2 ⟨(z,z,o,z)⟩) i3 ⟨(z,z,z,o)⟩

private theorem build_eq (v : V) : build v = ⟨v⟩ :=
  (by decide : ∀ a b d e : F, build (a,b,d,e) = ⟨(a,b,d,e)⟩)
    v.1 v.2.1 v.2.2.1 v.2.2.2

theorem from_differences {b : Bool} {f : K → F} (hf : Vanishes (if b then 4 else 3) f) :
    Degree b f := by
  have ok : PreservesBudget b build := advance (advance (advance (advance (origin b) _ _) _ _) _ _) _ _
  have p := ok _ f _ hf (budget b)
  exact Poly.eqv p (fun x => by rw [build_eq, Lean.Grind.Semiring.one_mul]; rfl)

theorem degree_iff (b : Bool) (f : K → F) :
    Degree b f ↔ AdditiveDegree (if b then 3 else 2) f := by
  constructor
  · intro h
    have t := differences (b := b) (f := coordinates f) h
    cases b <;> exact t
  · intro h
    apply from_differences
    cases b <;> exact h

/-- Exact loss on the full family defined only by the vanishing of
arbitrary fourth or third additive differences, respectively. -/
theorem exact_additive :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ s t : Six, s.items.Perm t.items → ∀ f, checkSum f s = checkSum f t) ∧
    (∀ f : K → F, AdditiveDegree 3 f → 81 ≤ missed f) ∧
    (∀ f : K → F, AdditiveDegree 2 f → 324 ≤ missed f) ∧
    (∃ f : K → F, AdditiveDegree 3 f ∧ missed f = 81) ∧
    (∃ f : K → F, AdditiveDegree 2 f ∧ missed f = 324) := by
  obtain ⟨l,d,p,e,a,b,⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩ := exact_field_returns
  exact ⟨l,d,p,e,fun w hw => a w ((degree_iff true w).mpr hw),
    fun w hw => b w ((degree_iff false w).mpr hw),
    ⟨f,(degree_iff true f).mp hf,ef⟩,⟨g,(degree_iff false g).mp hg,eg⟩⟩

end FormalResearch.Discrete.FiveDegree
