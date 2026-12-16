import FormalResearch.Discrete.FiveLedger

/-!
Endpoint refinement. For costs at most 234, the plane bound permits
sixteen additional codes. Inspect their gradients as a separate block.
The surviving 54 lanes have one of two leading codes; in either case a
translation kills both gradients simultaneously.
-/
namespace FormalResearch.Discrete.FiveAligned
open FiveSignal FiveLedger

def extra : List Nat :=
  [106,111,127,186,205,271,335,351,448,575,614,720,770,794,855,971]

def sites : List Nat :=
  [742,761,804,823,842,885,904,923,966,
   993,1012,1031,1074,1093,1112,1155,1174,1193,
   1220,1263,1282,1301,1344,1363,1382,1425,1444,
   5116,5151,5162,5197,5232,5243,5278,5313,5324,
   5351,5386,5421,5432,5467,5502,5513,5548,5583,
   5610,5621,5656,5691,5702,5737,5772,5783,5818]

private def ceiling := less bill [0,initial 1093,initial 1093,initial 1093]

private theorem screen : ceiling = members exceptional ||| members extra := by decide +kernel

theorem lists {n : Nat} (hn : n < 1093)
    (lo : amount n false false + amount n false true +
      (amount n true false + amount n true true) ≤ 13) :
    n ∈ exceptional ∨ n ∈ extra := by
  have e : total n [0,initial 1093,initial 1093,initial 1093] = 14 := by
    simp [total,val,low_bit hn,Nat.zero_testBit]
  have w : ceiling.testBit n = true := by
    rw [ceiling,less_read,e]
    simp only [bill,add_read,amount_read]
    omega
  rwa [screen,Nat.testBit_or,Bool.or_eq_true,members_read,members_read] at w

-- List-parametrized version of the constant minimization, reusing the
-- same gradient waves and the same verified zero indicator.
def curves (l : List Nat) (h j t s : Bool) (x : Vec) :=
  let y := seed h j t s x
  plus (spread l y.1,spread l y.2) (slope h j t x)

def column (l : List Nat) (h j t s : Bool) (c : T) :=
  sum3 fun x => sum3 fun y => sum3 fun z => [hit (curves l h j t s (x,y,z)) c]

def lookup (l : List Nat) (h j t s : Bool) (c : T) :=
  if c=0 then column l h j t s 0 else
  if c=1 then column l h j t s 1 else column l h j t s 2

def layer (l : List Nat) (h : Bool) (a b : T) : Bits :=
  pick fun c => pick fun d => sumBool fun t => sumBool fun j =>
    sumBool fun s => lookup l h j t s (constant a b c d h j t s)

def best (l : List Nat) :=
  pick fun a => pick fun b => add (layer l false a b) (layer l true a b)

def light (l : List Nat) := less (best l) [mask,mask,mask,mask,0,0,mask]

theorem first : light exceptional = members sites := by decide +kernel

theorem second : (light extra &&& initial 11664) = 0 := by decide +kernel

theorem lookup_read {i : Nat} (hi : i < 18225) (l : List Nat) (h j t s : Bool) (c : T) :
    total i (lookup l h j t s c) =
      count (fun x => read (curves l h j t s x) i + c) := by
  have e : lookup l h j t s c = column l h j t s c := by
    rcases (by decide : ∀ t : T, t=0 ∨ t=1 ∨ t=2) c with rfl|rfl|rfl <;> rfl
  simp only [e,column,sum3_read,count]
  simp only [total,Nat.mul_zero,Nat.add_zero,hit_read _ _ hi]

private theorem spot (l : List Nat) (k n : Nat) (hk : k < l.length)
    (e : ∀ x, (spread l x).testBit (729*k) = x.testBit n) :
    l[k]? = some n := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      have w := e (2^n)
      simp only [Nat.mul_zero,spread,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow] at w
      by_cases p : a=n
      · subst a
        rfl
      · simp [Ne.symm p] at w
    | succ k =>
      have d : ∀ x, (spread l x).testBit (729*k) = x.testBit n := by
        intro x
        have w := e x
        cases h : x.testBit a <;>
          simp only [spread,h,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
            Bool.false_eq_true,if_true,if_false,Nat.zero_testBit] at w <;>
          simpa [show ¬729*(k+1)<729 by omega,show 729*(k+1)≥729 by omega,
            show 729*(k+1)-729=729*k by omega] using w
      exact ih k (by simpa using hk) d

theorem lane {n : Nat} {l : List Nat} (m : n ∈ l) (hl : l.length ≤ 25)
    (u v : Vec) (a b c d e f : T)
    (small : side n u v a b c d false + side n u v a b e f true ≤ 78) :
    ∃ i : Nat, i < 729*l.length ∧ l[i/729]?=some n ∧ planeA i=u ∧ planeB i=v ∧
      (light l).testBit i = true := by
  obtain ⟨k,hk,r⟩ := locate m
  let j := 27*encode u+encode v
  let i := j+729*k
  have hj : j<729 := by
    have x := (inverses u).1
    have y := (inverses v).1
    unfold j
    omega
  have h : i < 729*l.length := by unfold i; omega
  have hi : i < 18225 := by omega
  obtain ⟨pa,pb⟩ := both u v k
  refine ⟨i,h,?_,pa,pb,?_⟩
  · rw [show i/729=k by unfold i; omega]
    exact spot l k n hk (by intro x; simpa using r x 0 (by decide))
  have readAt (h b t s : Bool) (x : Vec) : read (curves l h b t s x) i =
      read (seed h b t s x) n + even (dot3 x u) (dot3 x v) h b t := by
    have w (y : Signal) : read (spread l y.1,spread l y.2) i = read y n := by
      simp only [FiveSignal.read,i,r _ j hj]
    rw [curves,plus_read,w,slope_read hi]
    rw [show planeA i=u from pa,show planeB i=v from pb]
  have row (h : Bool) (x y : T) : total i (layer l h a b) ≤ side n u v a b x y h := by
    unfold layer
    refine Nat.le_trans (pick_le i _ x) ?_
    refine Nat.le_trans (pick_le i _ y) ?_
    apply Nat.le_of_eq
    have q (g : Bool → Bits) : total i (sumBool g) = bothSum (fun j => total i (g j)) := by
      rw [sumBool,add_read]
      rfl
    simp only [q,lookup_read hi,readAt,side]
    rfl
  have bound : total i (best l) ≤ 78 := by
    unfold best
    refine Nat.le_trans (pick_le i _ a) ?_
    refine Nat.le_trans (pick_le i _ b) ?_
    rw [add_read]
    exact Nat.le_trans (Nat.add_le_add (row false c d) (row true e f)) small
  have val79 : total i [mask,mask,mask,mask,0,0,mask]=79 := by
    have eq : mask.testBit i = true := low_bit hi
    simp [total,val,eq,Nat.zero_testBit]
  rw [light,less_read,val79]
  omega

def frame (n : Nat) (t : Vec) (j : Bool) : Vec :=
  (read (bendAt false j e1 t) n,read (bendAt false j e2 t) n,read (bendAt false j e3 t) n)

def winner (n : Nat) (u v : Vec) : Prop :=
  (n=92 ∨ n=392) ∧ ∃ x y z : T, frame n (x,y,z) false = u ∧ frame n (x,y,z) true = v

theorem aligned : ∀ i ∈ sites,
    let n := exceptional[i/729]?.getD 0
    (n=92 ∨ n=392) ∧ ∃ x y z : T,
      frame n (x,y,z) false = planeA i ∧ frame n (x,y,z) true = planeB i := by
  decide +kernel

theorem screen_endpoint {n : Nat} (hn : n < 1093)
    (lo : amount n false false + amount n false true +
      (amount n true false + amount n true true) ≤ 13) (u v : Vec) (a b c d e f : T)
    (small : side n u v a b c d false + side n u v a b e f true ≤ 78) :
    winner n u v := by
  rcases lists hn lo with m|m
  · obtain ⟨i,_,e,rfl,rfl,w⟩ := lane m (by decide) u v a b c d e f small
    rw [first,members_read] at w
    have t := aligned i w
    rw [e] at t
    exact t
  · obtain ⟨i,h,_,_,_,w⟩ := lane m (by decide) u v a b c d e f small
    have t : (light extra &&& initial 11664).testBit i = true := by
      rw [Nat.testBit_and,w,low_bit (show i<11664 from h)]
      rfl
    rw [second,Nat.zero_testBit] at t
    contradiction

def zero : Vec := (0,0,0)

/-- The four possibilities for a centered minimizer in normalized sign. -/
def Centered (n : Nat) (a b c d e f : T) : Prop :=
  c=0 ∧ d=0 ∧ e≠0 ∧ ((n=92 ∧ a=0 ∧ b=2 ∧ f = -e) ∨
    (n=392 ∧ a=1 ∧ b=0 ∧ f=e))

-- Each of 16 columns has three possible counts on 27 quotient
-- points. Five bits per count suffice; every entry is verified here.
private def price (n : Nat) (h j t s : Bool) (a : T) : Nat :=
  let p := if n=92 then 357499803282929556533519260951379433953288286826936419366982561334240646
    else 352485099713225698190933193369710069972490998809665215146383899168744652
  (p / 32^(24*h.toNat + 12*j.toNat + 6*t.toNat + 3*s.toNat + a.val))%32

set_option synthInstance.maxSize 2000 in
private theorem tab : ∀ n ∈ [92,392], ∀ h j t s : Bool, ∀ a : T,
    count (fun x => read (seed h j t s x) n + even (dot3 x zero) (dot3 x zero) h j t + a) =
    price n h j t s a := by decide +kernel

private def chargeAt (n : Nat) (a b c d : T) (h : Bool) :=
  bothSum fun t => bothSum fun j => bothSum fun s =>
    price n h j t s (constant a b c d h j t s)

private theorem charge_eq {n : Nat} (hn : n ∈ [92,392]) (a b c d : T) (h : Bool) :
    side n zero zero a b c d h = chargeAt n a b c d h := by
  have e (j t s : Bool) : count (expression n zero zero a b c d h j t s) =
      price n h j t s (constant a b c d h j t s) := tab n hn h j t s _
  simp only [side,e,chargeAt]

set_option synthInstance.maxSize 2000 in
theorem centered (n : Nat) (hn : n=92 ∨ n=392) (a b c d e f : T) :
    side n zero zero a b c d false + side n zero zero a b e f true = 78 ↔
    Centered n a b c d e f := by
  have h : n ∈ [92,392] := by simpa using hn
  rw [charge_eq h,charge_eq h]
  have t : ∀ n ∈ [92,392], ∀ a b c d e f : T,
      chargeAt n a b c d false + chargeAt n a b e f true = 78 ↔
      c=0 ∧ d=0 ∧ e≠0 ∧ ((n=92 ∧ a=0 ∧ b=2 ∧ f = -e) ∨
        (n=392 ∧ a=1 ∧ b=0 ∧ f=e)) := by decide +kernel
  exact t n h a b c d e f

end FormalResearch.Discrete.FiveAligned
