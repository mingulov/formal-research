import FormalResearch.Discrete.FiveDegree

/-!
Translation profiles for a scalar check of additive degree at most three.
A nonconstant response requires at least a quarter of all six-returns
to be missed. For a constant response the small ternary coefficient
table gives a separate pointwise restriction.
-/
namespace FormalResearch.Discrete.FiveGap
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree

def profile (f : K → F) (v : K) : Word := word (tr v.vec (coordinates f))
def score (w : Word) : Nat := axisLoss (w false) + axisLoss (w true)
def costs (f : K → F) (v : K) : Nat := score (profile f v)
def constantResponse (f : K → F) : Prop := ∀ v : K, profile f v = profile f 0

private theorem zeroAdd (x : K) : 0+x=x := by grind

theorem at_zero (f : K → F) : profile f 0 = word (coordinates f) := by
  have e : tr (0 : K).vec (coordinates f) = coordinates f := by
    funext x
    exact congrArg f (zeroAdd (⟨x⟩ : K))
  rw [profile, e]

theorem at_label (f : K → F) (v : K) (a : Bool) (r : Row) (s : Bool) :
    profile f v a r s = checkSum f (block v (dir (a,r,s))) := rfl

private theorem affine {f : K → F} (hf : AdditiveDegree 1 f) (x y : K) :
    f (x+y) = f x + f y - f 0 := by
  have e := hf y x 0
  unfold diff at e
  rw [zeroAdd, zeroAdd] at e
  grind

theorem linear_zero {f : K → F} (hf : AdditiveDegree 1 f)
    {s : Six} (h : Return s) : checkSum f s = 0 := by
  have e := h.2.1
  have p (x : K) : x^1 = x := by grind
  simp only [Six.p,Six.sum,p] at e
  have z := congrArg f e
  rw [affine hf,affine hf,affine hf,affine hf,affine hf] at z
  unfold checkSum
  grind

theorem delta (f : K → F) (v h : K) (a : Bool) (r : Row) (s : Bool) :
    profile (diff h f) v a r s = profile f (v+h) a r s - profile f v a r s := by
  have add (x : K) : v+x+h = v+h+x := by grind
  rw [at_label,at_label,at_label]
  simp only [checkSum, block, diff, add]
  grind

theorem profile_affine {f : K → F} (hf : AdditiveDegree 3 f)
    (v h : K) (a : Bool) (r : Row) (s : Bool) :
    profile f (v+h) a r s = profile f v a r s + profile (diff h f) 0 a r s := by
  have e : profile (diff v (diff h f)) 0 a r s = 0 := by
    rw [at_label]
    exact linear_zero (f := diff v (diff h f)) (hf h v) (block_return 0 (dir_ne (a,r,s)))
  rw [delta, zeroAdd, delta f v] at e
  grind

theorem profile_fits {f : K → F} (hf : AdditiveDegree 3 f) :
    ∃ p : Coeff, ∀ a r s, profile f 0 a r s = cell true p a r s := by
  rw [at_zero]
  exact shape ((degree_iff true f).mpr hf)

theorem delta_fits {f : K → F} (hf : AdditiveDegree 3 f) (h : K) :
    ∃ p : Coeff, ∀ a r s, profile (diff h f) 0 a r s = cell false p a r s := by
  rw [at_zero]
  exact shape ((degree_iff false (diff h f)).mpr (hf h))

private def bin (e : Pair) (n : Nat) : Prop :=
  if e.1 = z then
    if e.2 = z then n = 2 ∨ n = 8 else n = 1 ∨ n = 4
  else
    if e.2 = z then n = 1 ∨ n = 4 else n = 0 ∨ n = 3

private theorem bins (e q : Pair) :
    bin e (axisLoss (fun r s => evenRow e r + signedTerm true s (oddRow q r))) := by
  have h : ∀ a b u v : F,
      bin (a,b) (axisLoss (fun r s =>
        evenRow (a,b) r + signedTerm true s (oddRow (u,v) r))) := by
    unfold bin
    decide
  exact h e.1 e.2 q.1 q.2

private theorem geometry (e : Pair) :
    (e.1=z ∧ e.2=z ∧ (evenPart e true).1=z ∧ (evenPart e true).2=z) ∨
    (((e.1=z ∧ e.2≠z) ∨ (e.1≠z ∧ e.2=z)) ∧
      (evenPart e true).1≠z ∧ (evenPart e true).2≠z) ∨
    (e.1≠z ∧ e.2≠z ∧ (((evenPart e true).1=z ∧ (evenPart e true).2≠z) ∨
      ((evenPart e true).1≠z ∧ (evenPart e true).2=z))) := by
  rcases e with ⟨a,b⟩
  revert a b
  decide

def StaticCost (n : Nat) : Prop := n=1 ∨ n=4 ∨ n=7 ∨ n=10 ∨ n=16

theorem static_cost (p : Coeff) : StaticCost (score (cell true p)) := by
  have l : bin p.1 (axisLoss (cell true p false)) := bins p.1 p.2.1
  have r : bin (evenPart p.1 true) (axisLoss (cell true p true)) :=
    bins (evenPart p.1 true) p.2.2
  unfold bin at l r
  unfold StaticCost score
  rcases geometry p.1 with ⟨a,b,u,v⟩|⟨(⟨a,b⟩|⟨a,b⟩),u,v⟩|⟨a,b,(⟨u,v⟩|⟨u,v⟩)⟩
  all_goals simp only [a,b,u,v, if_true, if_false] at l r
  all_goals omega

def even (p : Pair) : Word := cell false (p,(z,z),(z,z))

private theorem even_cell (p : Coeff) : cell false p = even p.1 := rfl

theorem even_zeros (p : Pair) (h : p ≠ (z,z)) : score (even p) = 4 :=
  (by decide : ∀ x y : F, (x,y) ≠ (z,z) → score (even (x,y)) = 4) p.1 p.2 h

private theorem even_nil : ∀ a r s, even (z,z) a r s = 0 := by decide

def Moves (f : K → F) (h : K) (p : Pair) : Prop := profile (diff h f) 0 = even p

theorem movement {f : K → F} (hf : AdditiveDegree 3 f) (h : K) :
    ∃ p : Pair, Moves f h p := by
  obtain ⟨p,e⟩ := delta_fits hf h
  exact ⟨p.1, (funext fun a => funext fun r => funext fun s => e a r s).trans
    (even_cell p)⟩

theorem nonconstant {f : K → F} (hf : AdditiveDegree 3 f) (hc : ¬constantResponse f) :
    ∃ h p, Moves f h p ∧ p ≠ (z,z) := by
  apply Classical.byContradiction
  intro bad
  apply hc
  intro h
  obtain ⟨p,hp⟩ := movement hf h
  have eq : p = (z,z) := Classical.byContradiction fun ne => bad ⟨h,p,hp,ne⟩
  subst p
  unfold Moves at hp
  funext a r s
  have e := profile_affine hf 0 h a r s
  rw [zeroAdd, hp, even_nil] at e
  exact e.trans (Lean.Grind.Semiring.add_zero _)

def masked (d w : Word) : Word := fun a r s =>
  if d a r s = z then w a r s else o

private theorem three : ∀ x d : F,
    loss x + loss (x+d) + loss (x+d+d) + loss d =
      1 + 3 * loss (if d=z then x else o) := by decide

private theorem line (x y t d : Word)
    (e : ∀ a r s, y a r s = x a r s + d a r s)
    (g : ∀ a r s, t a r s = y a r s + d a r s) :
    score x + score y + score t + score d = 16 + 3*score (masked d x) := by
  have point (a r s) :
      loss (x a r s) + loss (y a r s) + loss (t a r s) + loss (d a r s) =
      1 + 3*loss (masked d x a r s) := by
    rw [g,e]
    exact three _ _
  have row (a r) :
      rowLoss (x a) r + rowLoss (y a) r + rowLoss (t a) r + rowLoss (d a) r =
      2 + 3*rowLoss (masked d x a) r := by
    have u := point a r false
    have v := point a r true
    unfold rowLoss
    omega
  have axis (a) :
      axisLoss (x a) + axisLoss (y a) + axisLoss (t a) + axisLoss (d a) =
      8 + 3*axisLoss (masked d x a) := by
    have i := row a r0
    have j := row a r1
    have k := row a r2
    have l := row a r3
    unfold axisLoss
    omega
  have w := axis false
  have z' := axis true
  unfold score
  omega

def stationary (f : K → F) (p : Pair) (v : K) : Nat :=
  score (masked (even p) (profile f v))

theorem lane {f : K → F} (hf : AdditiveDegree 3 f)
    {h : K} {p : Pair} (hp : Moves f h p) (ne : p ≠ (z,z)) (v : K) :
    costs f v + costs f (v+h) + costs f (v+h+h) = 12 + 3*stationary f p v := by
  unfold Moves at hp
  have e (y a r s) : profile f (y+h) a r s = profile f y a r s + even p a r s := by
    rw [profile_affine hf, hp]
  have t := line _ _ _ _ (e v) (e (v+h))
  rw [even_zeros p ne] at t
  unfold costs stationary
  omega

def mass (g : K → Nat) : Nat := allCenters fun v => g ⟨v⟩

private theorem sum_shift (f : F → Nat) (u : F) :
    sum3 (fun x => f (x+u)) = sum3 f := by
  have t : ∀ a : F, a=z ∨ a=o ∨ a=m := by decide
  rcases t u with rfl|rfl|rfl
  · rfl
  · change f o + f m + f z = f z + f o + f m
    omega
  · change f m + f z + f o = f z + f o + f m
    omega

theorem mass_shift (f : K → Nat) (u : K) : mass (fun v => f (v+u)) = mass f := by
  let a := u.vec.1
  let b := u.vec.2.1
  let d := u.vec.2.2.1
  let e := u.vec.2.2.2
  let g (x y t s : F) := f ⟨(x,y,t,s)⟩
  change (sum3 fun x => sum3 fun y => sum3 fun t => sum3 fun s =>
    g (x+a) (y+b) (t+d) (s+e)) = sum3 fun x => sum3 fun y => sum3 fun t =>
      sum3 fun s => g x y t s
  rw [sum_shift (fun x => sum3 fun y => sum3 fun t => sum3 fun s =>
    g x (y+b) (t+d) (s+e)) a]
  apply congrArg sum3
  funext x
  rw [sum_shift (fun y => sum3 fun t => sum3 fun s => g x y (t+d) (s+e)) b]
  apply congrArg sum3
  funext y
  rw [sum_shift (fun t => sum3 fun s => g x y t (s+e)) d]
  apply congrArg sum3
  funext t
  exact sum_shift (g x y t) e

private theorem sum_add (f g : F → Nat) :
    sum3 (fun x => f x+g x) = sum3 f + sum3 g := by
  simp only [sum3]
  omega

theorem mass_add (f g : K → Nat) :
    mass (fun v => f v + g v) = mass f + mass g := by
  unfold mass allCenters
  simp only [sum_add]

private theorem sum_scale (a : Nat) (g : F → Nat) :
    sum3 (fun x => a*g x) = a * sum3 g := by
  simp only [sum3, Nat.mul_add]

theorem mass_scale (a : Nat) (g : K → Nat) :
    mass (fun v => a*g v) = a*mass g := by
  unfold mass allCenters
  simp only [sum_scale]

theorem mass_const (n : Nat) : mass (fun _ => n) = 81*n := by
  simp only [mass, allCenters, sum3]
  omega

theorem mass_cost (f : K → F) : mass (costs f) = missed f := (missed_total f).symm

theorem translated_cost {f : K → F} (hf : AdditiveDegree 3 f)
    {h : K} {p : Pair} (hp : Moves f h p) (ne : p ≠ (z,z)) :
    missed f = 324 + mass (stationary f p) := by
  have sum := congrArg mass (funext (lane hf hp ne))
  have shift₂ := mass_shift (fun v => costs f (v+h)) h
  rw [mass_add, mass_add, mass_add, shift₂, mass_shift, mass_cost, mass_const,
    mass_scale] at sum
  omega

theorem nonconstant_bound {f : K → F} (hf : AdditiveDegree 3 f)
    (hc : ¬constantResponse f) : 324 ≤ missed f := by
  obtain ⟨_,_,hp,ne⟩ := nonconstant hf hc
  rw [translated_cost hf hp ne]
  exact Nat.le_add_right _ _

theorem constant_cost {f : K → F} (h : constantResponse f) :
    missed f = 81*score (profile f 0) := by
  have e : costs f = (fun _ => score (profile f 0)) := by
    funext v
    rw [costs,h v]
  rw [← mass_cost, e, mass_const]

/-- Below the quadratic optimum the entire profile of every cubic check
is translation-invariant, and its cost is the cubic optimum. -/
theorem gap {f : K → F} (hf : AdditiveDegree 3 f) (small : missed f < 324) :
    missed f = 81 ∧ constantResponse f ∧ ∀ v, costs f v = 1 := by
  have hc : constantResponse f := Classical.byContradiction fun no =>
    Nat.not_lt_of_ge (nonconstant_bound hf no) small
  obtain ⟨p,e⟩ := profile_fits hf
  have eq : profile f 0 = cell true p := funext fun a => funext fun r => funext fun s => e a r s
  have value := constant_cost hc
  have list := static_cost p
  rw [← eq] at list
  unfold StaticCost at list
  refine ⟨by omega,hc,fun v => ?_⟩
  rw [costs,hc v]
  omega

theorem next_value :
    (∀ f : K → F, AdditiveDegree 3 f → missed f = 81 ∨ 324 ≤ missed f) ∧
    (∃ f : K → F, AdditiveDegree 3 f ∧ missed f = 81) ∧
    (∃ f : K → F, AdditiveDegree 3 f ∧ missed f = 324) := by
  obtain ⟨_,_,_,_,_,_,a,⟨f,hf,cost⟩⟩ := exact_additive
  refine ⟨fun g hg => ?_,a,⟨f,?_,cost⟩⟩
  · by_cases h : missed g < 324
    · exact .inl (gap hg h).1
    · exact .inr (Nat.le_of_not_lt h)
  · intro u v w t x
    have e : ∀ y, diff w (diff v (diff u f)) y = 0 := hf u v w
    change diff w (diff v (diff u f)) (x+t) - diff w (diff v (diff u f)) x = 0
    rw [e,e]
    decide

def SilentCost (n : Nat) : Prop := n=0 ∨ n=1 ∨ n=2 ∨ n=4

private def band (e x y : Pair) : Nat := axisLoss fun r s =>
  if evenRow e r + z = z then
    evenRow x r + signedTerm true s (oddRow y r) else o

set_option maxHeartbeats 2000000 in
private theorem band_cost (e x y : Pair) (h : e ≠ (z,z)) :
    SilentCost (band e x y) ∧ (e.1 ≠ z → e.2 ≠ z → band e x y = 0) := by
  have verified : ∀ a b i j k l : F, (a,b) ≠ (z,z) →
      SilentCost (band (a,b) (i,j) (k,l)) ∧
      (a ≠ z → b ≠ z → band (a,b) (i,j) (k,l) = 0) := by
    unfold SilentCost
    decide
  exact verified e.1 e.2 x.1 x.2 y.1 y.2 h

theorem silent_cost (p : Pair) (q : Coeff) (ne : p ≠ (z,z)) :
    SilentCost (score (masked (even p) (cell true q))) := by
  let u := evenPart p true
  have left := band_cost p q.1 q.2.1 ne
  have nz : u ≠ (z,z) :=
    (by decide : ∀ a b : F, (a,b) ≠ (z,z) → evenPart (a,b) true ≠ (z,z)) p.1 p.2 ne
  have right := band_cost u (evenPart q.1 true) q.2.2 nz
  change SilentCost (band p q.1 q.2.1 + band u (evenPart q.1 true) q.2.2)
  rcases geometry p with ⟨a,b,_,_⟩|⟨_,a,b⟩|⟨a,b,_⟩
  · exact (ne (Prod.ext a b)).elim
  · rw [right.2 a b, Nat.add_zero]
    exact left.1
  · rw [left.2 a b, Nat.zero_add]
    exact right.1

def Transverse (p q : Pair) : Prop :=
  ∀ a r s, even p a r s = z → even q a r s ≠ z

set_option maxHeartbeats 1500000 in
theorem parallel_or_cross (p q : Pair) (ne : p ≠ (z,z)) :
    (∀ a r s, even p a r s = z → even q a r s = z) ∨ Transverse p q := by
  have test : ∀ i j k l : F, (i,j) ≠ (z,z) →
      (∀ a r s, even (i,j) a r s = z → even (k,l) a r s = z) ∨
      Transverse (i,j) (k,l) := by
    unfold Transverse
    decide
  exact test p.1 p.2 q.1 q.2 ne

private theorem triple : ∀ u v w : F, (u=z → v≠z) →
    loss (if u=z then w else o) + loss (if u=z then w+v else o) +
    loss (if u=z then w+v+v else o) = loss u := by decide

theorem cross_line {f : K → F} (hf : AdditiveDegree 3 f)
    {p q : Pair} {h : K} (ne : p ≠ (z,z)) (hq : Moves f h q)
    (tr : Transverse p q) (v : K) :
    stationary f p v + stationary f p (v+h) + stationary f p (v+h+h) = 4 := by
  let m (x : K) := masked (even p) (profile f x)
  have a (x i r s) : profile f (x+h) i r s = profile f x i r s + even q i r s := by
    unfold Moves at hq
    rw [profile_affine hf, hq]
  have e (i r s) :
      loss (m v i r s) + loss (m (v+h) i r s) + loss (m (v+h+h) i r s) =
      loss (even p i r s) := by
    unfold m masked
    rw [a v, a (v+h), a v]
    exact triple _ _ _ (tr i r s)
  have row (i r) :
      rowLoss (m v i) r + rowLoss (m (v+h) i) r + rowLoss (m (v+h+h) i) r =
      rowLoss (even p i) r := by
    have u := e i r false
    have w := e i r true
    unfold rowLoss
    omega
  have axis (i) :
      axisLoss (m v i) + axisLoss (m (v+h) i) + axisLoss (m (v+h+h) i) =
      axisLoss (even p i) := by
    have a₀ := row i r0
    have a₁ := row i r1
    have a₂ := row i r2
    have a₃ := row i r3
    unfold axisLoss
    omega
  have u := axis false
  have w := axis true
  change score (m v) + score (m (v+h)) + score (m (v+h+h)) = 4
  rw [← even_zeros p ne]
  unfold score
  omega

theorem cross_cost {f : K → F} (hf : AdditiveDegree 3 f)
    {p q : Pair} {h k : K} (hp : Moves f h p) (ne : p ≠ (z,z))
    (hq : Moves f k q) (tr : Transverse p q) : missed f = 432 := by
  have t := congrArg mass (funext (cross_line hf ne hq tr))
  have shift₂ := mass_shift (fun v => stationary f p (v+k)) k
  rw [mass_add, mass_add, shift₂, mass_shift, mass_const] at t
  rw [translated_cost hf hp ne]
  omega

theorem fixed_cost {f : K → F} (hf : AdditiveDegree 3 f)
    {p : Pair} {h : K} (hp : Moves f h p) (ne : p ≠ (z,z))
    (fixed : ∀ v, stationary f p v = stationary f p 0) :
    missed f = 324 + 81 * stationary f p 0 := by
  rw [translated_cost hf hp ne, funext fixed, mass_const]

theorem fixed_or_cross {f : K → F} (hf : AdditiveDegree 3 f)
    {p : Pair} (ne : p ≠ (z,z)) :
    (∀ v, stationary f p v = stationary f p 0) ∨
    (∃ k q, Moves f k q ∧ Transverse p q) := by
  by_cases h : ∃ k q, Moves f k q ∧ Transverse p q
  · exact .inr h
  left
  intro v
  obtain ⟨q,hq⟩ := movement hf v
  have par := (parallel_or_cross p q ne).resolve_right (fun t => h ⟨v,q,hq,t⟩)
  unfold stationary
  apply congrArg score
  funext i r s
  unfold masked
  split
  · next a =>
    unfold Moves at hq
    have e := profile_affine hf 0 v i r s
    rw [zeroAdd,hq,par i r s a] at e
    exact e.trans (Lean.Grind.Semiring.add_zero _)
  · rfl

def Candidate (n : Nat) : Prop :=
  n=81 ∨ n=324 ∨ n=405 ∨ n=432 ∨ n=486 ∨ n=567 ∨ n=648 ∨ n=810 ∨ n=1296

/-- Every cubic loss lies in this nine-element set. -/
theorem possibilities {f : K → F} (hf : AdditiveDegree 3 f) : Candidate (missed f) := by
  obtain ⟨w,e⟩ := profile_fits hf
  have origin : profile f 0 = cell true w :=
    funext fun a => funext fun r => funext fun s => e a r s
  by_cases hc : constantResponse f
  · rw [constant_cost hc,origin]
    have n := static_cost w
    unfold StaticCost at n
    unfold Candidate
    omega
  obtain ⟨h,p,hp,ne⟩ := nonconstant hf hc
  rcases fixed_or_cross hf ne with fixed|⟨k,q,hq,cross⟩
  · rw [fixed_cost hf hp ne fixed, stationary, origin]
    have n := silent_cost p w ne
    unfold SilentCost at n
    unfold Candidate
    omega
  · rw [cross_cost hf hp ne hq cross]
    unfold Candidate
    decide

end FormalResearch.Discrete.FiveGap
