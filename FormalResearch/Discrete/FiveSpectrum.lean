import FormalResearch.Discrete.FiveGap

/-!
Every candidate loss in the cubic restriction is attained. Verification
of a sparse witness only needs its origin profile and two entries of
the increment at each of four basis elements.
-/
namespace FormalResearch.Discrete.FiveSpectrum
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap

def basis (i : Row) : K :=
  match i.val with
  | 0 => ⟨(o,z,z,z)⟩
  | 1 => ⟨(z,o,z,z)⟩
  | 2 => ⟨(z,z,o,z)⟩
  | _ => ⟨(z,z,z,o)⟩

private def times (a : F) (u : K) : K :=
  if a=z then 0 else if a=o then u else u+u

private theorem span (x : K) :
    times x.vec.1 (basis r0) + times x.vec.2.1 (basis r1) +
    times x.vec.2.2.1 (basis r2) + times x.vec.2.2.2 (basis r3) = x :=
  (by decide : ∀ a b d e : F, times a (basis r0) + times b (basis r1) +
    times d (basis r2) + times e (basis r3) = ⟨(a,b,d,e)⟩)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

def slope (f : K → F) (i : Row) : Pair :=
  (profile f (basis i) false r0 false - profile f 0 false r0 false,
   profile f (basis i) false r1 false - profile f 0 false r1 false)

theorem slope_moves {f : K → F} (hf : AdditiveDegree 3 f) (i : Row) :
    Moves f (basis i) (slope f i) := by
  obtain ⟨p,hp⟩ := movement hf (basis i)
  unfold Moves at hp
  have inc (r : Row) : profile f (basis i) false r false - profile f 0 false r false =
      even p false r false := by
    have e := delta f 0 (basis i) false r false
    rw [show (0:K)+basis i = basis i by grind,hp] at e
    exact e.symm
  have h : slope f i = p := by
    unfold slope
    rw [inc,inc]
    exact (by decide : ∀ x y : F, (even (x,y) false r0 false,
      even (x,y) false r1 false) = (x,y)) p.1 p.2
  rw [h]
  exact hp

theorem lock {f : K → F} (hf : AdditiveDegree 3 f) {a : Bool} {r : Row} {s : Bool}
    (fixed : ∀ i, even (slope f i) a r s = z) (x : K) :
    profile f x a r s = profile f 0 a r s := by
  let P (h : K) := ∀ v, profile f (v+h) a r s = profile f v a r s
  have add {u w : K} (p : P u) (q : P w) : P (u+w) := by
    intro v
    rw [← Lean.Grind.Semiring.add_assoc, q, p]
  have base (i : Row) : P (basis i) := by
    intro v
    have e := slope_moves hf i
    unfold Moves at e
    rw [profile_affine hf,e,fixed i]
    exact Lean.Grind.Semiring.add_zero _
  have mul (j : F) (i : Row) : P (times j (basis i)) := by
    unfold times
    split
    · intro v
      rw [Lean.Grind.Semiring.add_zero]
    · split
      · exact base i
      · exact add (base i) (base i)
  have t := add (add (add (mul x.vec.1 r0) (mul x.vec.2.1 r1))
    (mul x.vec.2.2.1 r2)) (mul x.vec.2.2.2 r3)
  rw [span] at t
  have u := t 0
  rwa [show (0:K)+x=x by grind] at u

theorem static {f : K → F} (hf : AdditiveDegree 3 f)
    (hs : ∀ i, slope f i = (z,z)) : missed f = 81*score (profile f 0) := by
  apply constant_cost
  intro v
  funext a r s
  apply lock hf
  intro i
  rw [hs]
  exact (by decide : ∀ i r s, even (z,z) i r s = z) a r s

private def parallel (p q : Pair) : Prop :=
  q=(z,z) ∨ q=p ∨ q=(-p.1,-p.2)

private theorem inactive (p q : Pair) (h : parallel p q)
    (a : Bool) (r : Row) (s : Bool) (e : even p a r s = z) : even q a r s = z := by
  rcases h with rfl | rfl | rfl
  · exact (by decide : ∀ i r s, even (z,z) i r s = z) a r s
  · exact e
  · exact (by decide : ∀ x y : F, ∀ i r s,
       even (x,y) i r s = z → even (-x,-y) i r s = z) p.1 p.2 a r s e

theorem rank_one {f : K → F} (hf : AdditiveDegree 3 f) (p : Pair)
    (hp : slope f r0 = p) (ne : p ≠ (z,z))
    (hs : ∀ i, parallel p (slope f i)) : missed f = 324 + 81*stationary f p 0 := by
  have move := slope_moves hf r0
  rw [hp] at move
  apply fixed_cost hf move ne
  intro v
  unfold stationary
  apply congrArg score
  funext a r s
  unfold masked
  split
  · next e => exact lock hf (fun i => inactive _ _ (hs i) a r s e) v
  · rfl

theorem rank_two {f : K → F} (hf : AdditiveDegree 3 f)
    (p q : Pair) (hp : slope f r0 = p) (hq : slope f r1 = q)
    (ne : p ≠ (z,z)) (tr : Transverse p q) : missed f = 432 := by
  have m := slope_moves hf r0
  have n := slope_moves hf r1
  rw [hp] at m
  rw [hq] at n
  exact cross_cost hf m ne n tr

/-- Sparse coordinate-polynomial witnesses. -/
structure Cubic where
  value : Check
  valid : Poly true value

def Cubic.run (f : Cubic) : K → F := asField f.value

theorem Cubic.degree (f : Cubic) : AdditiveDegree 3 f.run := differences f.valid

def term (i j k : I) : Cubic := ⟨atom i j k, .base _ _ _ (Or.inl rfl)⟩
def CAdd (f g : Cubic) : Cubic :=
  ⟨fun x => f.value x + g.value x, .add f.valid g.valid⟩
def CSub (f g : Cubic) : Cubic :=
  ⟨fun x => f.value x + m * g.value x, .add f.valid (.scale m g.valid)⟩

def sq := term i0 i0 c
def mix := term i0 i1 c
def mon := term i0 i0 i1
def up := CSub mon (term i0 i1 i2)
def down := CAdd mon (term i0 i0 i2)
def folded := CAdd up (CSub (term i3 i4 i4) (term i2 i3 i4))
def blank := CSub sq sq

theorem ex432 : missed mon.run = 432 :=
  rank_two mon.degree (o,z) (m,m) (by decide) (by decide) (by decide)
    (by unfold Transverse; decide)

theorem ex486 : missed up.run = 486 := by
  rw [rank_one up.degree (m,z) (by decide) (by decide) (by unfold parallel; decide)]
  decide

theorem ex405 : missed (CAdd up sq).run = 405 := by
  rw [rank_one (CAdd up sq).degree (m,z) (by decide) (by decide)
    (by unfold parallel; decide)]
  decide

theorem ex648 : missed down.run = 648 := by
  rw [rank_one down.degree (o,o) (by decide) (by decide) (by unfold parallel; decide)]
  decide

theorem ex810 : missed folded.run = 810 := by
  rw [static folded.degree (by decide)]
  decide

theorem ex567 : missed (CAdd folded mix).run = 567 := by
  rw [static (CAdd folded mix).degree (by decide)]
  decide

theorem ex81 : missed (CAdd folded sq).run = 81 := by
  rw [static (CAdd folded sq).degree (by decide)]
  decide

theorem ex324 : missed sq.run = 324 := by
  rw [static sq.degree (by decide)]
  decide

theorem ex1296 : missed blank.run = 1296 := by
  rw [static blank.degree (by decide)]
  decide

/-- The exact support of the cubic miss distribution, not its multiplicities. -/
theorem cubic_spectrum (n : Nat) :
    (∃ f : K → F, AdditiveDegree 3 f ∧ missed f = n) ↔ Candidate n := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact possibilities hf
  · intro h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_, (CAdd folded sq).degree, ex81⟩
    · exact ⟨_, sq.degree, ex324⟩
    · exact ⟨_, (CAdd up sq).degree, ex405⟩
    · exact ⟨_, mon.degree, ex432⟩
    · exact ⟨_, up.degree, ex486⟩
    · exact ⟨_, (CAdd folded mix).degree, ex567⟩
    · exact ⟨_, down.degree, ex648⟩
    · exact ⟨_, folded.degree, ex810⟩
    · exact ⟨_, blank.degree, ex1296⟩

theorem optimal_iff {f : K → F} (hf : AdditiveDegree 3 f) :
    missed f = 81 ↔ constantResponse f ∧ score (profile f 0) = 1 := by
  constructor
  · intro h
    obtain ⟨_,hc,one⟩ := gap hf (by omega)
    exact ⟨hc,one 0⟩
  · rintro ⟨hc,one⟩
    rw [constant_cost hc,one]

theorem quadratic_static {f : K → F} (hf : AdditiveDegree 2 f) :
    constantResponse f := by
  intro v
  funext a r s
  have d : profile (diff v f) 0 a r s = 0 := by
    rw [at_label]
    exact linear_zero (f := diff v f) (hf v) (block_return 0 (dir_ne (a,r,s)))
  rw [delta, show (0 : K) + v = v by grind] at d
  grind

theorem quadratic_spectrum (n : Nat) :
    (∃ f : K → F, AdditiveDegree 2 f ∧ missed f = n) ↔ n = 324 ∨ n = 1296 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨p,e⟩ := shape ((degree_iff false f).mpr hf)
    have h : word (coordinates f) = even p.1 :=
      funext fun a => funext fun r => funext fun s => e a r s
    rw [constant_cost (quadratic_static hf),at_zero,h]
    by_cases ne : p.1 = (z,z)
    · rw [ne]
      decide
    · rw [even_zeros p.1 ne]
      decide
  · have poly : Poly false sq.value := .base i0 i0 c (Or.inr rfl)
    have b : Poly false blank.value := .add poly (.scale m poly)
    rintro (rfl|rfl)
    · exact ⟨sq.run,differences poly,ex324⟩
    · exact ⟨blank.run,differences b,ex1296⟩

/-- The count is on unordered, distinct six-returns. Only one extra
ternary check is allowed. The degree tests use iterated differences. -/
theorem exact_spectra :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ s t : Six, s.items.Perm t.items → ∀ f, checkSum f s = checkSum f t) ∧
    (∀ n, (∃ f : K → F, AdditiveDegree 2 f ∧ missed f = n) ↔ n = 324 ∨ n = 1296) ∧
    (∀ n, (∃ f : K → F, AdditiveDegree 3 f ∧ missed f = n) ↔
      n=81 ∨ n=324 ∨ n=405 ∨ n=432 ∨ n=486 ∨ n=567 ∨ n=648 ∨ n=810 ∨ n=1296) ∧
    (∀ f : K → F, AdditiveDegree 3 f → missed f < 324 →
      missed f = 81 ∧ constantResponse f ∧ ∀ v, costs f v = 1) := by
  obtain ⟨l,d,c',p,_⟩ := exact_additive
  exact ⟨l,d,c',p,quadratic_spectrum,cubic_spectrum,fun _ => gap⟩

end FormalResearch.Discrete.FiveSpectrum
