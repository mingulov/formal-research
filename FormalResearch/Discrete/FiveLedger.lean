import FormalResearch.Discrete.FiveSignal

/-!
Twenty-five blocks of 729 lanes, each a pair of three-coordinate
gradients. The arithmetic selection of the best constants keeps the
two even constants common to both axes. The two odd constants are
chosen independently on each axis. The interpretation in terms of
an actual function is deliberately separated from this calculation.
-/
namespace FormalResearch.Discrete.FiveLedger
open FiveSignal

def spread : List Nat → Nat → Nat
  | [], _ => 0
  | i::l, x => (if x.testBit i then 2^729-1 else 0) ||| (spread l x <<< 729)

def wide (x : Signal) := (spread exceptional x.1, spread exceptional x.2)

/-- These eight linear forms on 24 probes are justified separately. -/
def centreCode (h b t : Bool) : Nat :=
  if h then
    if t then (if b then 10409472 else 104609524263)
    else if b then 2914774 else 209218374000
  else
    if t then (if b then 104606078857 else 209211464713)
    else if b then 209209702251 else 104608317981

def centre (h b t : Bool) (s : Fin 24) : T :=
  ⟨centreCode h b t / 3^s.val % 3, Nat.mod_lt _ (by decide)⟩

def changeSign (b : Bool) (v : Signal) := if b then turn v else v

def row (b t : Bool) (x y : Signal) :=
  if t then (if b then minus x y else plus x y) else if b then y else x

def seed (h b t s : Bool) (x : Vec) :=
  let a := linear (centre h b t)
  let c := changeSign (!t) (bendAt h b x x)
  let d := changeSign s (row b t (oddSlope h false x) (oddSlope h true x))
  plus a (plus c d)

def slope (h b t : Bool) (x : Vec) :=
  let u := along x (wave 243 3) (wave 81 4) (wave 27 5)
  let v := along x (wave 9 6) (wave 3 7) (wave 1 8)
  changeSign t (projection h b u v)

def response (h b t s : Bool) (x : Vec) :=
  plus (wide (seed h b t s x)) (slope h b t x)

def initial (n : Nat) : Nat := 2^n-1
def mask := initial 18225

def hit (z : Signal) (c : T) : Nat :=
  if c=0 then cut mask (unitMask z) else if c=1 then minusMask z else z.1

def sum3 (g : T → Bits) : Bits := add (add (g 0) (g 1)) (g 2)

def fee (h b t s : Bool) (c : T) : Bits :=
  sum3 fun x => sum3 fun y => sum3 fun z => [hit (response h b t s (x,y,z)) c]

def even (a b : T) (h j t : Bool) :=
  let x := if h then (if j then a+b else a-b) else if j then b else a
  if t then -x else x

def odd (x y : T) (j t : Bool) :=
  if t then (if j then x-y else x+y) else if j then y else x

/-- Use the same three evaluation trees for every constant choice. -/
def table (h j t s : Bool) (c : T) : Bits :=
  if c=0 then fee h j t s 0 else if c=1 then fee h j t s 1 else fee h j t s 2

def charges (h : Bool) (a b x y : T) (j t : Bool) :=
  let l := even a b h j t
  let r := odd x y j t
  add (table h j t false (l+r)) (table h j t true (l-r))

def sumBool (g : Bool → Bits) := add (g false) (g true)
def pick (g : T → Bits) := lower (lower (g 0) (g 1)) (g 2)

def billAt (h : Bool) (a b : T) : Bits :=
  pick fun x => pick fun y => sumBool fun t => sumBool fun j => charges h a b x y j t

def due := pick fun a => pick fun b => add (billAt false a b) (billAt true a b)
def failed := less due [0,mask,mask,mask,0,0,mask]

theorem locate {n : Nat} {l : List Nat} (m : n ∈ l) :
    ∃ k, k < l.length ∧ ∀ x j : Nat, j < 729 →
      (spread l x).testBit (j+729*k) = x.testBit n := by
  induction l with
  | nil => simp at m
  | cons i l ih =>
    rcases List.mem_cons.mp m with rfl | q
    · refine ⟨0,by simp,?_⟩
      intro x j hj
      cases h : x.testBit n <;>
        simp only [spread,h,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
          Bool.false_eq_true,if_true,if_false,Nat.zero_testBit] <;>
        simp [hj,show ¬j≥729 by omega]
    · obtain ⟨k,hk,e⟩ := ih q
      refine ⟨k+1,by simpa using hk,?_⟩
      intro x j hj
      cases h : x.testBit i <;>
        simp only [spread,h,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
          Bool.false_eq_true,if_true,if_false,Nat.zero_testBit] <;>
        simp [show j+729*(k+1)≥729 by omega,show ¬j+729*(k+1)<729 by omega,
          show j+729*(k+1)-729=j+729*k by omega,e x j hj]

def digit (n : Nat) : T := ⟨(n+2)%3,Nat.mod_lt _ (by decide)⟩
def trit (x : T) := (x.val+1)%3
def encode (v : Vec) := 9*trit v.1+3*trit v.2.1+trit v.2.2
def decode (i : Nat) : Vec := (digit (i/9),digit (i/3),digit i)

theorem inverses (u : Vec) : encode u < 27 ∧ decode (encode u) = u :=
  (by decide : ∀ a b c : T, encode (a,b,c) < 27 ∧ decode (encode (a,b,c)) = (a,b,c))
    u.1 u.2.1 u.2.2

def planeA (i : Nat) : Vec := (digit (i/243),digit (i/81),digit (i/27))
def planeB (i : Nat) : Vec := (digit (i/9),digit (i/3),digit i)

theorem both (u v : Vec) (k : Nat) :
    let i := 27*encode u + encode v + 729*k
    planeA i = u ∧ planeB i = v := by
  have ⟨a,d⟩ := inverses u
  have ⟨b,e⟩ := inverses v
  refine ⟨Eq.trans ?_ d,Eq.trans ?_ e⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Fin.ext <;>
    dsimp only [planeA,planeB,decode,digit] <;> omega

def dot3 (x u : Vec) := x.1 * u.1 + x.2.1 * u.2.1 + x.2.2 * u.2.2

theorem sign_read (t : Bool) (v : Signal) (i : Nat) :
    read (changeSign t v) i = if t then -read v i else read v i := by
  cases t <;> simp [changeSign,turn_read]

theorem row_read (b t : Bool) (x y : Signal) (i : Nat) :
    read (row b t x y) i = odd (read x i) (read y i) b t := by
  cases t <;> cases b <;> simp [row,odd,plus_read,sub_read]

theorem slope_read {i : Nat} (hi : i<18225) (h b t : Bool) (x : Vec) :
    read (slope h b t x) i = even (dot3 x (planeA i)) (dot3 x (planeB i)) h b t := by
  have a0 : read (wave 243 3) i = digit (i/243) := by
    exact wave_read 243 3 i (by decide) (by omega)
  have a1 : read (wave 81 4) i = digit (i/81) := by
    exact wave_read 81 4 i (by decide) (by omega)
  have a2 : read (wave 27 5) i = digit (i/27) := by
    exact wave_read 27 5 i (by decide) (by omega)
  have a3 : read (wave 9 6) i = digit (i/9) := by
    exact wave_read 9 6 i (by decide) (by omega)
  have a4 : read (wave 3 7) i = digit (i/3) := by
    exact wave_read 3 7 i (by decide) (by omega)
  have a5 : read (wave 1 8) i = digit i := by
    simpa only [Nat.div_one,digit] using wave_read 1 8 i (by decide) (by omega)
  cases h <;> cases b <;>
    simp only [slope,sign_read,projection,if_true,if_false,Bool.false_eq_true,
      plus_read,sub_read,along_read,a0,a1,a2,a3,a4,a5,dot3,planeA,planeB,even]

theorem covers {n : Nat} (m : n ∈ exceptional) (u v : Vec) :
    ∃ i : Nat, i < 18225 ∧ ∀ h b t s x, read (response h b t s x) i =
      read (seed h b t s x) n + even (dot3 x u) (dot3 x v) h b t := by
  obtain ⟨k,hk,e⟩ := locate m
  rw [show exceptional.length=25 by decide] at hk
  let j := 27*encode u + encode v
  have c := (inverses u).1
  have d := (inverses v).1
  have hj : j < 729 := by unfold j; omega
  have hi : j+729*k<18225 := by omega
  refine ⟨j+729*k,hi,?_⟩
  intro h b t s x
  have eq (y : Signal) : read (wide y) (j+729*k) = read y n := by
    simp only [FiveSignal.read,wide,e _ j hj]
  rw [response,plus_read,eq,slope_read hi,(both u v k).1,(both u v k).2]

def loss (a : T) : Nat := if a=0 then 1 else 0

theorem low_bit {w i : Nat} (h : i<w) : (initial w).testBit i = true := by
  rw [initial,Nat.testBit_two_pow_sub_one,decide_eq_true h]

theorem hit_read (u : Signal) (c : T) {i : Nat} (h : i < 18225) :
    val (hit u c) i = loss (read u i + c) := by
  have e : mask.testBit i = true := low_bit h
  rcases (by decide : ∀ t : T, t=0 ∨ t=1 ∨ t=2) c with rfl|rfl|rfl <;>
    simp [hit,val,cut_bit,unitMask,minusMask,e,Nat.testBit_or,FiveSignal.read] <;>
    cases u.1.testBit i <;> cases u.2.testBit i <;> decide

def three (g : T → Nat) := g 0 + g 1 + g 2

def count (g : Vec → T) :=
  three fun x => three fun y => three fun z => loss (g (x,y,z))

theorem sum3_read (i : Nat) (g : T → Bits) :
    total i (sum3 g) = three (fun x => total i (g x)) := by
  rw [sum3,add_read,add_read]
  rfl

theorem table_eq (h j t s : Bool) (c : T) :
    table h j t s c = fee h j t s c := by
  rcases (by decide : ∀ t : T, t=0 ∨ t=1 ∨ t=2) c with rfl|rfl|rfl <;> rfl

theorem table_read {i : Nat} (hi : i < 18225) (h j t s : Bool) (c : T) :
    total i (table h j t s c) =
      count (fun x => read (response h j t s x) i + c) := by
  simp only [table_eq,fee,sum3_read,count]
  simp only [total,Nat.mul_zero,Nat.add_zero,hit_read _ _ hi]

theorem pick_le (i : Nat) (g : T → Bits) (a : T) :
    total i (pick g) ≤ total i (g a) := by
  rw [pick,lower_read,lower_read]
  rcases (by decide : ∀ t : T, t=0 ∨ t=1 ∨ t=2) a with rfl|rfl|rfl <;> omega

def bothSum (p : Bool → Nat) := p false + p true

def constant (a b c d : T) (h j t s : Bool) :=
  if s then even a b h j t - odd c d j t else even a b h j t + odd c d j t

def expense (i : Nat) (a b c d : T) (h : Bool) : Nat :=
  bothSum fun t => bothSum fun j => bothSum fun s =>
    count fun x => read (response h j t s x) i + constant a b c d h j t s

theorem axis_bound {i : Nat} (hi : i < 18225) (a b c d : T) (h : Bool) :
    total i (billAt h a b) ≤ expense i a b c d h := by
  unfold billAt
  refine Nat.le_trans (pick_le i _ c) ?_
  refine Nat.le_trans (pick_le i _ d) ?_
  apply Nat.le_of_eq
  have e (g : Bool → Bits) : total i (sumBool g) = bothSum (fun j => total i (g j)) := by
    rw [sumBool,add_read]
    rfl
  simp only [e,charges,add_read,table_read hi,expense]
  rfl

theorem constants_bound {i : Nat} (hi : i < 18225) (a b c d e f : T) :
    total i due ≤ expense i a b c d false + expense i a b e f true := by
  unfold due
  refine Nat.le_trans (pick_le i _ a) ?_
  refine Nat.le_trans (pick_le i _ b) ?_
  rw [add_read]
  exact Nat.add_le_add (axis_bound hi a b c d false) (axis_bound hi a b e f true)

/-- Binary 78 = 64 + 8 + 4 + 2. No low lane in the full rectangle. -/
theorem no_low : failed = 0 := by decide +kernel

theorem threshold {i : Nat} (h : i < 18225) : 78 ≤ total i due := by
  have e : (less due [0,mask,mask,mask,0,0,mask]).testBit i ≠ true := by
    change failed.testBit i ≠ true
    rw [no_low,Nat.zero_testBit]
    decide
  rw [Ne,less_read] at e
  have b : mask.testBit i = true := low_bit h
  have u : total i [0,mask,mask,mask,0,0,mask] = 78 := by
    simp [total,val,b,Nat.zero_testBit]
  rw [u] at e
  omega

def expression (n : Nat) (u v : Vec) (a b c d : T) (h j t s : Bool) (x : Vec) :=
  read (seed h j t s x) n + even (dot3 x u) (dot3 x v) h j t + constant a b c d h j t s

def side (n : Nat) (u v : Vec) (a b c d : T) (h : Bool) :=
  bothSum fun t => bothSum fun j => bothSum fun s =>
    count (expression n u v a b c d h j t s)

/-- All gradient pairs and all choices of the six constants are
accounted for; the even constants are shared between the two axes. -/
theorem ledger {n : Nat} (m : n ∈ exceptional) (u v : Vec) (a b c d e f : T) :
    78 ≤ side n u v a b c d false + side n u v a b e f true := by
  obtain ⟨i,h,p⟩ := covers m u v
  have eq (h : Bool) (x y : T) : expense i a b x y h = side n u v a b x y h := by
    simp only [expense,p,side]
    rfl
  have le := Nat.le_trans (threshold h) (constants_bound h a b c d e f)
  rw [eq,eq] at le
  exact le

end FormalResearch.Discrete.FiveLedger
