import Init

/-!
Finite parallel arithmetic for ternary functions. A pair of natural
numbers represents many F₃ values at once. All operations are proved
pointwise; no native evaluator or external bit-set oracle is used.
-/
namespace FormalResearch.Discrete.FiveSignal
abbrev T := Fin 3
abbrev Signal := Nat × Nat

def cut (x y : Nat) := x ^^^ (x &&& y)

theorem cut_bit (x y i : Nat) : (cut x y).testBit i = (x.testBit i && !y.testBit i) := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

def read (x : Signal) (i : Nat) : T :=
  if x.1.testBit i then 1 else if x.2.testBit i then 2 else 0

def unitMask (x : Signal) := x.1 ||| x.2
def minusMask (x : Signal) := cut x.2 x.1
def nil : Signal := (0,0)
def turn (x : Signal) : Signal := (minusMask x,x.1)
def plus (x y : Signal) : Signal :=
  (cut x.1 (unitMask y) ||| cut y.1 (unitMask x) ||| (minusMask x &&& minusMask y),
   cut (minusMask x) (unitMask y) ||| cut (minusMask y) (unitMask x) ||| (x.1 &&& y.1))
def minus (x y : Signal) := plus x (turn y)
def times (x y : Signal) : Signal :=
  ((x.1 &&& y.1) ||| (minusMask x &&& minusMask y),
   (x.1 &&& minusMask y) ||| (minusMask x &&& y.1))

theorem nil_read (i : Nat) : read nil i = 0 := by simp [nil,read,Nat.zero_testBit]

theorem unit_read (x : Signal) (i : Nat) :
    (unitMask x).testBit i = decide (read x i ≠ 0) := by
  rw [unitMask,Nat.testBit_or,read]
  cases x.1.testBit i <;> cases x.2.testBit i <;> decide

theorem minus_read (x : Signal) (i : Nat) :
    (minusMask x).testBit i = decide (read x i = 2) := by
  rw [minusMask,cut_bit,read]
  cases x.1.testBit i <;> cases x.2.testBit i <;> decide

theorem turn_read (x : Signal) (i : Nat) : read (turn x) i = -read x i := by
  simp only [turn,read,minusMask,cut_bit]
  by_cases h : x.1.testBit i <;> by_cases t : x.2.testBit i <;> simp [h,t] <;> decide

theorem plus_read (x y : Signal) (i : Nat) : read (plus x y) i = read x i + read y i := by
  simp only [plus,read,cut_bit,unitMask,minusMask,Nat.testBit_or,Nat.testBit_and]
  cases x.1.testBit i <;> cases x.2.testBit i <;>
    cases y.1.testBit i <;> cases y.2.testBit i <;> decide

theorem sub_read (x y : Signal) (i : Nat) : read (minus x y) i = read x i - read y i := by
  rw [minus,plus_read,turn_read]
  exact (by decide : ∀ a b : T, a + -b = a-b) _ _

theorem times_read (x y : Signal) (i : Nat) : read (times x y) i = read x i * read y i := by
  simp only [times,read,cut_bit,minusMask,Nat.testBit_or,Nat.testBit_and]
  cases x.1.testBit i <;> cases x.2.testBit i <;>
    cases y.1.testBit i <;> cases y.2.testBit i <;> decide

def triple (n x : Nat) := x ||| (x <<< n) ||| (x <<< (2*n))
def tile (w x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => triple (w*3^k) (tile w x k)

theorem tile_bit {w x : Nat} (h : ∀ j, w ≤ j → x.testBit j = false) (k i : Nat) :
    (tile w x k).testBit i = (decide (i < w*3^k) && x.testBit (i%w)) := by
  induction k generalizing i with
  | zero =>
    rw [tile,Nat.pow_zero,Nat.mul_one]
    by_cases t : i<w
    · rw [Nat.mod_eq_of_lt t,decide_eq_true t,Bool.true_and]
    · rw [h i (by omega),decide_eq_false t,Bool.false_and]
  | succ k ih =>
    let n := w*3^k
    rw [tile,triple,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftLeft,ih,ih,ih,Nat.pow_succ,← Nat.mul_assoc w (3^k) 3,
      show w*3^k=n from rfl]
    have rem (j : Nat) : (j+n)%w = j%w := Nat.add_mul_mod_self_left _ _ _
    have rem2 (j : Nat) : (j+2*n)%w = j%w := by
      rw [show j+2*n=j+n+n by omega,rem,rem]
    by_cases a : i<n
    · simp only [decide_eq_true a,decide_eq_false (show ¬ i≥n by omega),
        decide_eq_false (show ¬ i≥2*n by omega),decide_eq_true (show i<n*3 by omega)]
      simp
    have r : (i-n)%w = i%w := by rw [← rem (i-n),Nat.sub_add_cancel (by omega)]
    by_cases b : i<2*n
    · simp only [decide_eq_false a,decide_eq_true (show i≥n by omega),
        decide_eq_false (show ¬ i≥2*n by omega),decide_eq_true (show i<n*3 by omega),
        decide_eq_true (show i-n<n by omega),r]
      simp
    have s : (i-2*n)%w = i%w := by rw [← rem2 (i-2*n),Nat.sub_add_cancel (by omega)]
    by_cases c : i<n*3
    · simp only [decide_eq_false a,decide_eq_false (show ¬ i-n<n by omega),
        decide_eq_true (show i≥2*n by omega),decide_eq_true c,
        decide_eq_true (show i-2*n<n by omega),s]
      simp
    · simp only [decide_eq_false a,decide_eq_false (show ¬ i-n<n by omega),
        decide_eq_false c,decide_eq_false (show ¬ i-2*n<n by omega)]
      simp

def wave (w k : Nat) : Signal :=
  (tile (w*3) ((2^w-1) <<< (2*w)) k, tile (w*3) (2^w-1) k)

theorem wave_read (w k i : Nat) (p : 0 < w) (h : i < w*3*3^k) :
    read (wave w k) i = ⟨(i/w+2)%3,Nat.mod_lt _ (by decide)⟩ := by
  have a (j : Nat) (b : w*3 ≤ j) : (2^w-1 : Nat).testBit j = false := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_false (by omega)]
  have b (j : Nat) (c : w*3 ≤ j) : ((2^w-1 : Nat) <<< (2*w)).testBit j = false := by
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_false (show ¬ j-2*w<w by omega), Bool.and_false]
  dsimp only [read,wave]
  rw [tile_bit a,tile_bit b,decide_eq_true h,Bool.true_and,Bool.true_and,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  let j := i%(w*3)
  rw [show i%(w*3)=j from rfl]
  have r : j/w = i/w%3 := Nat.mod_mul_right_div_self _ _ _
  have t : j<w*3 := Nat.mod_lt _ (by omega)
  by_cases low : j<w
  · have d := Nat.div_eq_of_lt low
    simp only [decide_eq_false (show ¬ j≥2*w by omega),Bool.false_and,decide_eq_true low]
    apply Fin.ext
    change _ = (i/w+2)%3
    rw [Nat.add_mod,← r,d]
    rfl
  by_cases hi : j≥2*w
  · have d : j/w=2 := Nat.div_eq_of_lt_le hi (by omega)
    simp only [decide_eq_true hi,decide_eq_true (show j-2*w<w by omega),Bool.true_and]
    apply Fin.ext
    change _ = (i/w+2)%3
    rw [Nat.add_mod,← r,d]
    rfl
  · have d : j/w=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [decide_eq_false hi,Bool.false_and,decide_eq_false low]
    apply Fin.ext
    change _ = (i/w+2)%3
    rw [Nat.add_mod,← r,d]
    rfl


abbrev Bits := List Nat
def val (x i : Nat) := (x.testBit i).toNat

def total (i : Nat) : Bits → Nat
  | [] => 0
  | x :: xs => val x i + 2 * total i xs

def carry (x y c : Nat) := (x &&& y) ||| ((x ^^^ y) &&& c)

theorem full (x y c i : Nat) :
    val (x ^^^ y ^^^ c) i + 2 * val (carry x y c) i = val x i + val y i + val c i := by
  simp only [val,carry,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> decide

private def addBit : Bits → Nat → Bits
  | [], c => [c]
  | x :: xs, c => (x ^^^ c) :: addBit xs (x &&& c)

private theorem addBit_read (i : Nat) (x : Bits) (c : Nat) :
    total i (addBit x c) = total i x + val c i := by
  induction x generalizing c with
  | nil => simp [addBit,total]
  | cons a x ih =>
    rw [addBit,total,total,ih]
    have t : val (a ^^^ c) i + 2 * val (a &&& c) i = val a i + val c i := by
      simp only [val,Nat.testBit_xor,Nat.testBit_and]
      cases a.testBit i <;> cases c.testBit i <;> decide
    omega

private def merge : Bits → Bits → Nat → Bits
  | [], y, c => addBit y c
  | x :: xs, [], c => addBit (x :: xs) c
  | x :: xs, y :: ys, c => (x ^^^ y ^^^ c) :: merge xs ys (carry x y c)

private theorem merge_read (i : Nat) (x y : Bits) (c : Nat) :
    total i (merge x y c) = total i x + total i y + val c i := by
  induction x generalizing y c with
  | nil => simp [merge,total,addBit_read]
  | cons a x ih =>
    cases y with
    | nil => rw [merge,addBit_read,show total i [] = 0 from rfl,Nat.add_zero]
    | cons b y =>
      rw [merge,total,total,total,ih]
      have t := full a b c i
      omega

def add (x y : Bits) : Bits := merge x y 0

theorem add_read (i : Nat) (x y : Bits) :
    total i (add x y) = total i x + total i y := by
  simp [add,merge_read,val,Nat.zero_testBit]

def union : Bits → Nat
  | [] => 0
  | x :: xs => x ||| union xs

theorem union_bit (i : Nat) (x : Bits) : (union x).testBit i = decide (total i x ≠ 0) := by
  induction x with
  | nil => simp [union,Nat.zero_testBit,total]
  | cons a x ih =>
    rw [union,Nat.testBit_or,ih,total,val]
    cases a.testBit i <;> simp <;> omega

private def lessAux : Bits → Bits → Nat → Nat
  | [], y, c => union y ||| c
  | x :: xs, [], c => cut c (union (x::xs))
  | x :: xs, y :: ys, c => lessAux xs ys (cut (y ||| c) x ||| (y &&& c))

private theorem lessAux_read (i : Nat) (x y : Bits) (c : Nat) :
    (lessAux x y c).testBit i = true ↔ total i x < total i y + val c i := by
  induction x generalizing y c with
  | nil =>
    rw [lessAux,Nat.testBit_or,union_bit,total,val]
    cases c.testBit i <;> simp <;> omega
  | cons a x ih =>
    cases y with
    | nil =>
      rw [lessAux,cut_bit,union_bit,show total i [] = 0 from rfl,val]
      cases c.testBit i <;> simp <;> omega
    | cons b y =>
      rw [lessAux,ih,total,total]
      simp only [val,cut_bit,Nat.testBit_or,Nat.testBit_and]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp <;> omega

def less (x y : Bits) := lessAux x y 0

theorem less_read (i : Nat) (x y : Bits) :
    (less x y).testBit i = true ↔ total i x < total i y := by
  simp [less,lessAux_read,val,Nat.zero_testBit]

private def select (t : Nat) : Bits → Bits → Bits
  | [], y => y.map (fun b => cut b t)
  | x :: xs, [] => (x::xs).map (fun a => a &&& t)
  | x :: xs, y :: ys => ((x &&& t) ||| cut y t) :: select t xs ys

private theorem select_read (i : Nat) (t : Nat) (x y : Bits) :
    total i (select t x y) = if t.testBit i then total i x else total i y := by
  induction x generalizing y with
  | nil =>
    rw [select]
    induction y with
    | nil => simp [total]
    | cons b y ih =>
      cases p : t.testBit i <;> simp [p] at ih <;>
        simp [List.map,total,val,cut_bit,ih,p]
  | cons a x ih =>
    cases y with
    | nil =>
      rw [select]
      have e (w : Bits) : total i (w.map fun c => c &&& t) =
          if t.testBit i then total i w else 0 := by
        induction w with
        | nil => simp [total]
        | cons b y h =>
          cases p : t.testBit i <;> simp [p] at h <;>
            simp [List.map,total,val,Nat.testBit_and,h,p]
      exact e _
    | cons b y =>
      rw [select,total,ih]
      cases p : t.testBit i <;> simp [total,val,cut_bit,Nat.testBit_or,Nat.testBit_and,p]

def lower (x y : Bits) := select (less x y) x y

theorem lower_read (i : Nat) (x y : Bits) :
    total i (lower x y) = min (total i x) (total i y) := by
  simp only [lower,select_read,less_read]
  split <;> omega


def scale (a : T) (x : Signal) : Signal :=
  if a=0 then nil else if a=1 then x else turn x

theorem scale_read (a : T) (x : Signal) (i : Nat) :
    read (scale a x) i = a * read x i := by
  unfold scale
  split
  · rw [nil_read]
    grind
  split
  · grind
  · rw [turn_read]
    grind

def dot (a b c : T) (x y z : Signal) := plus (plus (scale a x) (scale b y)) (scale c z)

theorem dot_read (a b c : T) (x y z : Signal) (i : Nat) :
    read (dot a b c x y z) i = a * read x i + b * read y i + c * read z i := by
  simp only [dot,plus_read,scale_read]

def height (u d : Bool) : Nat := if d then 2 else if u then 1 else 0
def rate (u d m : Bool) : Nat := if m then 3 + height u d else 2 * height u d

/-- Each lane carries a lower charge. Its three flags are: a nonzero
binary minor, a split minor, and a moving pair on the radical. -/
def groupCharge (u d m : Nat) : Bits :=
  [cut m (cut u d),cut (u ^^^ m) d,d ||| (u &&& m)]

theorem group_read (u d m i : Nat) :
    total i (groupCharge u d m) = rate (u.testBit i) (d.testBit i) (m.testBit i) := by
  simp only [groupCharge,total,val,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,cut_bit]
  cases u.testBit i <;> cases d.testBit i <;> cases m.testBit i <;> decide

def low (n : Nat) (x : Bits) := less x [2^n-1,0,2^n-1,2^n-1]

theorem low_read {n i : Nat} (h : i<n) (x : Bits) :
    (low n x).testBit i = true ↔ total i x < 13 := by
  rw [low,less_read]
  have e : total i [2^n-1,0,2^n-1,2^n-1] = 13 := by
    simp [total,val,Nat.testBit_two_pow_sub_one,h,Nat.zero_testBit]
  rw [e]

/- The seven variable lanes, five dependent slots and the odd
coefficient table are matched to the quartic probes separately. -/
def signal (s : Fin 24) : Signal :=
  let a := wave 729 0; let b := wave 243 1; let c := wave 81 2; let d := wave 27 3
  let e := wave 9 4; let f := wave 3 5; let g := wave 1 6
  match s.val with
  | 8 => (plus (plus c (turn d)) g)
  | 9 => (plus (plus (plus (plus (plus (turn a) c) d) (turn e)) f) (turn g))
  | 10 => (plus (plus (plus (plus (turn a) (turn c)) d) (turn e)) (turn g))
  | 11 => (plus (plus (turn a) (turn d)) (turn f))
  | 12 => (plus (plus (plus (plus b (turn c)) (turn e)) (turn f)) g)
  | 13 => a
  | 14 => b
  | 15 => c
  | 16 => d
  | 17 => e
  | 18 => f
  | 19 => g
  | _ => nil

def oddCode (j i : Fin 4) : Nat :=
  match 4*j.val+i.val with
  | 0 => 3486784401
  | 1 => 10460353203
  | 2 => 31381059609
  | 3 => 94143178827
  | 4 => 265000083505
  | 5 => 181317300910
  | 6 => 149936001791
  | 7 => 226643985986
  | 8 => 101128933725
  | 9 => 146446785476
  | 10 => 90665207595
  | 11 => 205729828492
  | 12 => 271975868857
  | 13 => 184802216710
  | 14 => 212700995807
  | _ => 258030868565


def coefficient (j i : Fin 4) (s : Fin 24) : T :=
  ⟨oddCode j i / 3^s.val % 3,Nat.mod_lt _ (by decide)⟩

def linear (p : Fin 24 → T) :=
  ((List.finRange 24).map (fun s => scale (p s) (signal s))).foldr plus nil

def axis (h b : Bool) : Fin 4 := if h then (if b then 3 else 2) else (if b then 1 else 0)

def projection (h b : Bool) (x y : Signal) : Signal :=
  if h then (if b then plus x y else minus x y) else if b then y else x

abbrev Vec := T × T × T

def e1 : Vec := (1,0,0)
def e2 : Vec := (0,1,0)
def e3 : Vec := (0,0,1)

def along (x : Vec) (u v w : Signal) := dot x.1 x.2.1 x.2.2 u v w

def oddSlope (h b : Bool) (u : Vec) : Signal :=
  let j := axis h b
  along u (linear (coefficient 1 j)) (linear (coefficient 2 j)) (linear (coefficient 3 j))

def bendAt (h b : Bool) (u v : Vec) : Signal :=
  let a := projection h b (signal 8) (signal 9)
  let c := projection h b (signal 10) (signal 11)
  let d := projection h b (signal 12) (signal 13)
  let e := projection h b (signal 14) (signal 15)
  let f := projection h b (signal 16) (signal 17)
  let g := projection h b (signal 18) (signal 19)
  along u (along v a c d) (along v c e f) (along v d f g)

def minor (h b : Bool) (p : Vec × Vec) : Signal :=
  let a := bendAt h b p.1 p.1
  let c := bendAt h b p.1 p.2
  let d := bendAt h b p.2 p.2
  minus (times a d) (times c c)

def motion (h b : Bool) (x : Vec) : Nat :=
  let w := unitMask (oddSlope h false x) ||| unitMask (oddSlope h true x)
  let j := unitMask (bendAt h b x e1) ||| unitMask (bendAt h b x e2) |||
    unitMask (bendAt h b x e3)
  cut w j

def planes : List (Vec × Vec) :=
  [((0,1,0),(1,0,1)),((0,1,2),(1,0,1)),((0,1,1),(1,0,2)),
   ((0,1,1),(1,0,1)),((0,0,1),(1,0,0))]

def rays : List Vec :=
  [(0,0,1),(0,1,0),(0,1,1),(0,1,2),(1,0,0),(1,0,1),(1,0,2),
   (1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2)]

def major (h b : Bool) := union (planes.map (fun p => unitMask (minor h b p)))
def splitMinor (h b : Bool) := union (planes.map (fun p => minusMask (minor h b p)))
def move (h b : Bool) := union (rays.map (motion h b))

def charge (h b : Bool) : Bits := groupCharge (major h b) (splitMinor h b) (move h b)
def bill : Bits :=
  add (add (charge false false) (charge false true)) (add (charge true false) (charge true true))

def exceptional : List Nat :=
  [42,92,125,149,285,309,368,392,453,495,578,611,635,
   654,656,669,691,728,746,769,792,826,894,942,1018]

def members (l : List Nat) := union (l.map (fun i => 2^i))

/-- Exact evaluation of the packed predicate, before identifying the
flags with facts about the response of a field check. -/
theorem low_codes : low 1093 bill = members exceptional := by decide +kernel


theorem union_map {α : Type} (l : List α) (f : α → Nat) (i : Nat) :
    (union (l.map f)).testBit i = true ↔ ∃ x, x ∈ l ∧ (f x).testBit i = true := by
  induction l with
  | nil => simp [union,Nat.zero_testBit]
  | cons a l ih =>
    simp only [List.map_cons,union,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (e|⟨x,p,t⟩)
      · exact ⟨a,Or.inl rfl,e⟩
      · exact ⟨x,Or.inr p,t⟩
    · rintro ⟨x,rfl|p,t⟩
      · exact Or.inl t
      · exact Or.inr ⟨x,p,t⟩

theorem members_read (i : Nat) (l : List Nat) : (members l).testBit i = true ↔ i ∈ l := by
  rw [members,union_map]
  simp [Nat.testBit_two_pow]

def amount (i : Nat) (h b : Bool) :=
  rate ((major h b).testBit i) ((splitMinor h b).testBit i) ((move h b).testBit i)

theorem amount_read (i : Nat) (h b : Bool) : total i (charge h b) = amount i h b :=
  group_read _ _ _ _

theorem filter_iff {i : Nat} (h : i<1093) :
    amount i false false + amount i false true + (amount i true false + amount i true true) < 13
    ↔ i ∈ exceptional := by
  have e := low_read h bill
  rw [low_codes,members_read] at e
  simp only [bill,add_read,amount_read] at e
  exact e.symm

theorem linear_read (p : Fin 24 → T) (i : Nat) :
    read (linear p) i =
      ((List.finRange 24).map (fun s => p s * read (signal s) i)).sum := by
  unfold linear
  induction List.finRange 24 with
  | nil => simp [nil_read]
  | cons a l ih =>
    simp only [List.map_cons,List.foldr_cons,plus_read,scale_read,List.sum_cons,ih]

theorem along_read (i : Nat) (x : Vec) (u v w : Signal) :
    read (along x u v w) i = x.1 * read u i + x.2.1 * read v i + x.2.2 * read w i :=
  dot_read _ _ _ _ _ _ _

end FormalResearch.Discrete.FiveSignal
