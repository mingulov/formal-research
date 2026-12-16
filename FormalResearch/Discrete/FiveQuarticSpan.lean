import FormalResearch.Discrete.FivePlane

/-!
A structural induction principle for arbitrary ternary functions on K
with identically vanishing fifth differences. Modulo cubics it suffices
to test nineteen reduced quartic monomials, with no independence
assumption and no field-interpolation oracle.
-/
namespace FormalResearch.Discrete.FiveQuarticSpan
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum FivePlane

abbrev Top := Fin 19

def indices (j : Top) : List Row :=
  match j.val with
  | 0 => [r0,r0,r1,r1]
  | 1 => [r0,r0,r1,r2]
  | 2 => [r0,r0,r1,r3]
  | 3 => [r0,r0,r2,r2]
  | 4 => [r0,r0,r2,r3]
  | 5 => [r0,r0,r3,r3]
  | 6 => [r0,r1,r1,r2]
  | 7 => [r0,r1,r1,r3]
  | 8 => [r0,r1,r2,r2]
  | 9 => [r0,r1,r2,r3]
  | 10 => [r0,r1,r3,r3]
  | 11 => [r0,r2,r2,r3]
  | 12 => [r0,r2,r3,r3]
  | 13 => [r1,r1,r2,r2]
  | 14 => [r1,r1,r2,r3]
  | 15 => [r1,r1,r3,r3]
  | 16 => [r1,r2,r2,r3]
  | 17 => [r1,r2,r3,r3]
  | _ => [r2,r2,r3,r3]

def coord (i : Row) : I := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def monomial : List Row → Check
  | [] => fun _ => o
  | i :: t => fun x => entry (coord i) x * monomial t x

def basic (i : Top) : K → F := asField (monomial (indices i))

private theorem permute {s t : List Row} (e : s.Perm t) : monomial s = monomial t := by
  induction e with
  | nil => rfl
  | cons i h ih =>
    funext x
    rw [monomial,monomial,ih]
  | swap =>
    funext x
    simp only [monomial]
    exact (by decide : ∀ a b t : F, a*(b*t)=b*(a*t)) _ _ _
  | trans _ _ h t => exact h.trans t

structure Closed (P : Check → Prop) : Prop where
  low : ∀ {f}, Poly true f → P f
  top : ∀ i : Top, P (monomial (indices i))
  add : ∀ {f g}, P f → P g → P (fun x => f x + g x)
  scale : ∀ (a : F) {f}, P f → P (fun x => a * f x)

variable {P : Check → Prop}

private theorem same {f g : Check} (h : P f) (e : ∀ x, f x = g x) : P g :=
  (funext e) ▸ h

private theorem reduced (h : Closed P) (i j k l : Row) :
    P (monomial [i,j,k,l]) := by
  have cover : ∀ i j k l : Row, (∃ a b : Row, [i,j,k,l].Perm [a,a,a,b]) ∨
      ∃ t : Top, [i,j,k,l].Perm (indices t) := by decide
  rcases cover i j k l with ⟨a,b,e⟩|⟨t,e⟩
  · rw [permute e]
    apply h.low
    refine .eqv (.base (coord a) (coord b) c (Or.inr rfl)) ?_
    intro x
    exact (by decide : ∀ u v : F, u*v*o=u*(u*(u*(v*o)))) _ _
  · rw [permute e]
    exact h.top t

private def Budget (Q : Check → Prop) : Nat → Check → Prop
  | 0, _ => True
  | n+1, w => Q w ∧ ∀ i : Row, Budget Q n (fun x => w x * entry (coord i) x)

private theorem budget (h : Closed P) : Budget P 5 (fun _ => (1 : F)) := by
  have t := h.low (.base c c c (Or.inr rfl))
  have a (i : Row) : P (fun x => 1 * entry (coord i) x) :=
    same (h.low (.base c (coord i) c (Or.inr rfl))) (fun _ => Lean.Grind.Semiring.mul_one _)
  have b (i j : Row) : P (fun x => 1 * entry (coord i) x * entry (coord j) x) := by
    simp only [Lean.Grind.Semiring.one_mul]
    exact same (h.low (.base (coord i) (coord j) c (Or.inr rfl)))
      (fun _ => Lean.Grind.Semiring.mul_one _)
  have d (i j k : Row) :
      P (fun x => 1 * entry (coord i) x * entry (coord j) x * entry (coord k) x) := by
    simp only [Lean.Grind.Semiring.one_mul]
    exact h.low (.base _ _ _ (Or.inl rfl))
  refine ⟨t,fun i => ⟨a i,fun j => ⟨b i j,fun k => ⟨d i j k,
    fun l => ⟨same (reduced h i j k l) ?_,fun _ => trivial⟩⟩⟩⟩⟩
  intro x
  exact (by decide : ∀ a b c d : F, a*(b*(c*(d*o))) = 1*a*b*c*d) _ _ _ _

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

private def step (g : V → K) (i : Row) (u : K) : V → K := fun x =>
  if entry (coord i) x = z then g x else if entry (coord i) x = o then g x+u else g x+u+u

private theorem interpolate : ∀ a b c t w : F,
    w*a + (w*t*(b-a) + (w*t*(c-b-(b-a)) + (-1)*(w*t*t*(c-b-(b-a))))) =
      w*(if t=z then a else if t=o then b else c) := by decide

private def Stable (Q : Check → Prop) (g : V → K) : Prop :=
  ∀ (n : Nat) (f : K → F) (w : Check), Vanishes n f → Budget Q n w →
    Q (fun x => w x * f (g x))

private theorem origin (h : Closed P) : Stable P (fun _ => 0) := by
  intro n f w hf hw
  cases n with
  | zero =>
    exact same (h.scale 0 (h.low (.base c c c (Or.inr rfl)))) (fun x => by rw [hf 0]; grind)
  | succ n => exact same (h.scale (f 0) hw.1) (fun _ => by grind)

private theorem advance (h : Closed P) {g : V → K} (a : Stable P g)
    (i : Row) (u : K) : Stable P (step g i u) := by
  intro n f w hf hw
  have p := a n f w hf hw
  cases n with
  | zero => exact same p (fun x => by rw [hf _,hf _])
  | succ n =>
    have d := a n (diff u f) _ (hf u) (hw.2 i)
    have d' := a n (diff u (diff u f)) _ ((mono (hf u)) u) (hw.2 i)
    have q : P (fun x => w x * entry (coord i) x * entry (coord i) x *
        diff u (diff u f) (g x)) := by
      cases n with
      | zero =>
        exact same d (fun x => by rw [hf u (g x), show diff u (diff u f) (g x) = 0 from
          (mono (hf u)) u (g x)]; grind)
      | succ n => exact a n _ _ (hf u u) ((hw.2 i).2 i)
    refine same (h.add p (h.add d (h.add d' (h.scale (-1) q)))) ?_
    intro x
    unfold step diff
    rw [interpolate]
    split <;> first | rfl | split <;> rfl

private def build : V → K :=
  step (step (step (step (fun _ => 0)
    r0 (basis r0)) r1 (basis r1)) r2 (basis r2)) r3 (basis r3)

private theorem build_eq (v : V) : build v = ⟨v⟩ :=
  (by decide : ∀ a b d e : F, build (a,b,d,e) = ⟨(a,b,d,e)⟩)
    v.1 v.2.1 v.2.2.1 v.2.2.2

theorem generate {f : K → F} (hf : AdditiveDegree 4 f) (h : Closed P) :
    P (coordinates f) := by
  have ok : Stable P build :=
    advance h (advance h (advance h (advance h (origin h) _ _) _ _) _ _) _ _
  have p := ok _ f _ hf (budget h)
  exact same p (fun x => by rw [build_eq,Lean.Grind.Semiring.one_mul]; rfl)

theorem quartic_induction (Q : (K → F) → Prop)
    (low : ∀ g, AdditiveDegree 3 g → Q g) (top : ∀ i, Q (basic i))
    (add : ∀ g h, Q g → Q h → Q (fun x => g x+h x))
    (scale : ∀ a g, Q g → Q (fun x => a*g x))
    {f : K → F} (hf : AdditiveDegree 4 f) : Q f := by
  have h : Closed (fun t => Q (asField t)) := by
    refine ⟨fun {t} p => low _ (differences p),top,?_,?_⟩
    · exact fun {s t} a b => add (asField s) (asField t) a b
    · exact fun a {t} b => scale a (asField t) b
  exact generate hf h


end FormalResearch.Discrete.FiveQuarticSpan
