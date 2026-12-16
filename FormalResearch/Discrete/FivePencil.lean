import FormalResearch.Discrete.FiveNarrow
import FormalResearch.Discrete.FiveFlat

/-!
A dual obstruction to two simultaneous rank-one forms on a silent
axis. Seven linear tests suffice. The supplied rows and two bit sets
are proposals only: the proof checks them on the monomial basis and
on every nonzero ternary vector, then proves the general implication.
-/
namespace FormalResearch.Discrete.FivePencil
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuarticSpan FiveQuartic

abbrev Port := Fin 28
abbrev Test := Fin 7

private def high (s : Port) : Bool := decide (s.val%2=1)

private def idx (s : Port) (b : Bool) : Slot :=
  ⟨(2*(s.val/2)+(if b then 1 else 0)) % 24,Nat.mod_lt _ (by decide)⟩

private def axis (s : Port) : Row := ⟨((s.val-20)/2)%4,Nat.mod_lt _ (by decide)⟩

private def indices (s : Port) : Row × Row :=
  match address (idx s false) with
  | .second i j _ => (i,j)
  | _ => (r0,r0)

def chart (h : Bool) (v : Slot → F) (s : Port) : F :=
  if s.val < 20 then atDir (v (idx s false),v (idx s true)) (group h (high s))
  else pair (FiveFlat.weights (axis s) (group h (high s))) v

def row (h : Bool) (j : Test) (s : Port) : F :=
  let t := match (if h then 7 else 0)+j.val with
    | 0 => 1174425878
    | 1 => 24675131
    | 2 => 130804172
    | 3 => 50660254
    | 4 => 397783890
    | 5 => 463751537916
    | 6 => 885644102652
    | 7 => 1192885920
    | 8 => 7218881
    | 9 => 158697019
    | 10 => 390454091
    | 11 => 463759706551
    | 12 => 885660315086
    | _ => 7820875388630
  ⟨(t/3^s.val)%3,Nat.mod_lt _ (by decide)⟩

private theorem pair_add {n : Nat} (x y v : Fin n → F) :
    pair x (fun i => y i + v i) = pair x y + pair x v := by
  unfold pair
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem pair_mul {n : Nat} (a : F) (x y : Fin n → F) :
    pair x (fun i => a * y i) = a * pair x y := by
  unfold pair
  induction List.finRange n with
  | nil => exact (by decide : ∀ a : F, z = a*z) a
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem pair_zero {n : Nat} (x : Fin n → F) :
    pair x (fun _ => z) = z := by
  unfold pair
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind


private theorem chart_add (h : Bool) (v w : Slot → F) :
    chart h (fun i => v i + w i) = fun s => chart h v s + chart h w s := by
  funext s
  unfold chart
  split
  · exact (by decide : ∀ a b x y : F, ∀ i : Row, atDir (a+x,b+y) i =
      atDir (a,b) i + atDir (x,y) i) _ _ _ _ _
  · exact pair_add _ _ _

private theorem chart_mul (h : Bool) (a : F) (v : Slot → F) :
    chart h (fun i => a * v i) = fun s => a * chart h v s := by
  funext s
  unfold chart
  split
  · exact (by decide : ∀ a x y : F, ∀ i : Row, atDir (a*x,a*y) i =
      a * atDir (x,y) i) _ _ _ _
  · exact pair_mul _ _ _

private theorem chart_zero (h : Bool) : chart h (fun _ => z) = fun _ => z := by
  funext s
  unfold chart
  split
  · exact (by decide : ∀ i, atDir (z,z) i=z) _
  · exact pair_zero _

private theorem entries : ∀ h : Bool, ∀ j : Test, ∀ t : Top,
    pair (row h j) (chart h (column t)) = z := by decide +kernel

theorem tests {f : K → F} (hf : AdditiveDegree 4 f) (h : Bool) (j : Test) :
    pair (row h j) (chart h (probes f)) = z := by
  apply quartic_induction (fun g => pair (row h j) (chart h (probes g)) = z) _ _ _ _ hf
  · intro g d
    rw [probes_cubic d,chart_zero,pair_zero]
  · intro t
    rw [columns,entries]
  · intro g r a b
    rw [probes_add,chart_add,pair_add,a,b]
    decide
  · intro t g a
    rw [probes_mul,chart_mul,pair_mul,a]
    exact (by decide : ∀ a : F, a*z=z) _

private theorem quadratic_ports (f : K → F) (s : Port) (p : s.val < 20) :
    (probes f (idx s false),probes f (idx s true)) =
      bend f (basis (indices s).1) (basis (indices s).2) := by
  have cases20 : ∀ t : Port, t.val < 20 →
    t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 := by decide
  rcases cases20 s p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem odd_ports {f : K → F} (hf : AdditiveDegree 4 f)
    {h : Bool} (silent : ∀ u i, odd f h u i=z) (i : Row) (b : Bool) :
    pair (FiveFlat.weights i (group h b)) (probes f) = z := by
  rw [← FiveFlat.recover hf]
  have a := silent (basis i) (if b then r1 else r0)
  rw [odd,col_diff,col_diff] at a
  cases h <;> cases b <;> exact a

def vector (b : Bool) (d : Row → F) (s : Port) : F :=
  if s.val < 20 ∧ high s = b then d (indices s).1 * d (indices s).2 else z

def encode (q : Test → F) : Nat :=
  (q 0).val + 3*(q 1).val + 9*(q 2).val + 27*(q 3).val +
    81*(q 4).val + 243*(q 5).val + 729*(q 6).val

def marked (h : Bool) (n : Nat) : Bool :=
  let a := if h then
    0x40000000000000040200000000000000000001000000000000080000000000010000002000000000000010000000000000000000800010000010000000000000000020180000000000000000000000001000000000020180000000000000000000000000800000000080000000000000000000000000000000000000000000000000000000000000000000000000000040020000000000000c00000840000000000000000000000000000000000000000000000000000000000000040000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000002000000000040000000000000000c00000040000000000000000000000048200008
  else
    0x4000000000000000000002000000000020100000000000000000000010000000000000000000000000000000000000000000000000000000000000080000000200000000000002000800000000000000000000000000000000020000280000000000000200000000010000002002000000000000200b00000000000400000000000000900000000000000000000000000000000000000000000000010000000000000000000100000000004002000000000000000008000200000000000000000002000000002000000000000000000000101000000000000040000000000000000420000000400000800000000000000000000000000000000000000000200000020000000000000
  Nat.testBit a n

def values (h b : Bool) (d : Row → F) (j : Test) :=
  pair (row h j) (vector b d)


set_option maxHeartbeats 2000000 in
private theorem separated : ∀ h : Bool, ∀ a b c d : F,
    let v := (a,b,c,d)
    v ≠ zero →
    marked h (encode (values h false (linearWord v))) = true ∧
    ∀ t : F, t ≠ z → marked h (encode fun j => t * values h true (linearWord v) j) = false :=
  by decide +kernel


private theorem disjoint {h : Bool} {d e : Row → F} {t : F}
    (nd : ∃ i, d i≠z) (ne : ∃ i, e i≠z) (nt : t≠z)
    (eq : ∀ j, values h false d j = t * values h true e j) : False := by
  have pack (g : Row → F) (ng : ∃ i, g i≠z) : ∃ v : V, v≠zero ∧ linearWord v=g := by
    let v : V := (g r0,g r1,g r2,g r3)
    have l : linearWord v = g := by
      funext i
      rcases (by decide : ∀ i : Row, i=r0 ∨ i=r1 ∨ i=r2 ∨ i=r3) i with
        rfl|rfl|rfl|rfl <;> rfl
    refine ⟨v,?_,l⟩
    intro b
    obtain ⟨i,p⟩ := ng
    rw [← l,b] at p
    exact p ((by decide : ∀ k, linearWord zero k = z) i)
  obtain ⟨u,pu,a⟩ := pack d nd
  obtain ⟨v,pv,b⟩ := pack e ne
  have x := (separated h u.1 u.2.1 u.2.2.1 u.2.2.2 pu).1
  have y := (separated h v.1 v.2.1 v.2.2.1 v.2.2.2 pv).2 t nt
  change marked h (encode (values h false (linearWord u))) = true at x
  change marked h (encode fun j => t * values h true (linearWord v) j) = false at y
  rw [a,funext eq] at x
  rw [b] at y
  exact Bool.false_ne_true (y.symm.trans x)

theorem incompatible {f : K → F} (hf : AdditiveDegree 4 f) {h : Bool}
    (squares : ∀ b, Square f (group h b)) (silent : ∀ u i, odd f h u i=z) : False := by
  obtain ⟨a,d,na,nd,x⟩ := squares false
  obtain ⟨b,e,nb,ne,y⟩ := squares true
  have shape : chart h (probes f) =
      fun s => a * vector false d s + b * vector true e s := by
    funext s
    unfold chart vector
    by_cases p : s.val < 20
    · rw [if_pos p,quadratic_ports f s p]
      cases eq : high s
      · simp only [p,and_self,if_true,Bool.false_eq_true,and_false,if_false]
        change form f (group h false) (basis (indices s).1) (basis (indices s).2) = _
        rw [x]
        grind
      · simp only [p,and_self,if_true,Bool.true_eq_false,and_false,if_false]
        change form f (group h true) (basis (indices s).1) (basis (indices s).2) = _
        rw [y]
        grind
    · simp only [p,if_false,false_and,odd_ports hf silent]
      grind
  have nt : -(a*b) ≠ z :=
    (by decide : ∀ a b : F, a≠z → b≠z → -(a*b) ≠ z) _ _ na nb
  apply disjoint (h := h) nd ne nt
  intro j
  have t := tests hf h j
  rw [shape,pair_add,pair_mul,pair_mul] at t
  exact (by decide : ∀ a b x y : F, a≠z → a*x + b*y=z → x= -(a*b)*y)
    a b _ _ na t

/-- A nonzero translation preserves all sixteen translated responses
of any degree-at-most-four check strictly below the example at 234. -/
theorem period_below {f : K → F} (hf : AdditiveDegree 4 f) (small : missed f < 234) :
    ∃ u : K, u ≠ 0 ∧ ∀ k x, col f k (x+u) = col f k x := by
  apply Classical.byContradiction
  intro bad
  have r : Rigid f := fun u t => Classical.byContradiction fun ne => bad ⟨u,ne,t⟩
  obtain ⟨h,a,b⟩ := obstruction hf r small
  exact incompatible hf a b

end FormalResearch.Discrete.FivePencil
