import Init

/-!
Finite six-block model. The point (a,b,c,d) represents a cyclic vector
(a,b,c,d,−a−b−c−d). Blocks at v are v and the translates by v of each
nonzero five-cycle. All coordinate arithmetic is in Fin 3.
-/
namespace FormalResearch.Discrete.FiveCycle

abbrev F := Fin 3
abbrev z : F := ⟨0, by decide⟩
abbrev o : F := ⟨1, by decide⟩
abbrev m : F := ⟨2, by decide⟩
abbrev V := F × F × F × F
abbrev Check := V → F
abbrev I := Fin 6
abbrev c : I := ⟨5, by decide⟩
abbrev Row := Fin 4
abbrev r0 : Row := ⟨0, by decide⟩
abbrev r1 : Row := ⟨1, by decide⟩
abbrev r2 : Row := ⟨2, by decide⟩
abbrev r3 : Row := ⟨3, by decide⟩
def zero : V := (z,z,z,z)

def plus (v w : V) : V :=
  (v.1+w.1,v.2.1+w.2.1,v.2.2.1+w.2.2.1,v.2.2.2+w.2.2.2)
def last (v : V) : F := -(v.1+v.2.1+v.2.2.1+v.2.2.2)
def rot (v : V) : V := (v.2.1,v.2.2.1,v.2.2.2,last v)

def entry (i : I) (v : V) : F :=
  match i.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2
  | 4 => last v
  | _ => o

def point (h : Bool) (r : Row) (s : Bool) : V :=
  let (a,b,d,e) := match h, r.val with
    | false, 0 => (z,z,z,o)
    | false, 1 => (z,z,o,z)
    | false, 2 => (z,o,o,m)
    | false, _ => (z,o,m,o)
    | true, 0 => (z,z,o,o)
    | true, 1 => (z,o,m,m)
    | true, 2 => (z,o,z,o)
    | true, _ => (o,o,o,o)
  if s then (-a,-b,-d,-e) else (a,b,d,e)

def sumBlock (f : Check) (u : V) : F :=
  f zero + f u + f (rot u) + f (rot (rot u)) +
  f (rot (rot (rot u))) + f (rot (rot (rot (rot u))))

def tr (v : V) (f : Check) : Check := fun x => f (plus v x)
def atom (i j k : I) : Check := fun x => entry i x * entry j x * entry k x

/-- Ternary polynomials of total degree ≤3 (true) or ≤2 (false).
Five coordinate restrictions and the constant coordinate are available. -/
inductive Poly (three : Bool) : Check → Prop where
  | base (i j k : I) (ok : three = true ∨ k = c) : Poly three (atom i j k)
  | add {f g} : Poly three f → Poly three g → Poly three (fun x => f x + g x)
  | scale (a : F) {f} : Poly three f → Poly three (fun x => a * f x)
  | eqv {f g} : Poly three f → (∀ x, f x = g x) → Poly three g

private theorem shuffle : ∀ a b d e : F, (a+b)+(d+e)=(a+d)+(b+e) := by decide
private theorem distrib : ∀ a b d : F, a*(b+d)=a*b+a*d := by decide

def offset (i : I) (v : V) : F := if i = c then z else entry i v
private theorem at_shift (i : I) (v w : V) :
    entry i (plus v w) = offset i v + entry i w := by
  have h : ∀ j : I, j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨
      j = ⟨3,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = c := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rfl
  change -(v.1+w.1+(v.2.1+w.2.1)+(v.2.2.1+w.2.2.1)+(v.2.2.2+w.2.2.2)) =
    -(v.1+v.2.1+v.2.2.1+v.2.2.2) + -(w.1+w.2.1+w.2.2.1+w.2.2.2)
  rw [shuffle v.1, shuffle (v.1+v.2.1), shuffle (v.1+v.2.1+v.2.2.1)]
  exact (by decide : ∀ a b : F, -(a+b) = -a + -b) _ _

private theorem expand3 : ∀ a b d x y t : F,
    x*y*t + (a*(y*t*o) + (b*(x*t*o) + (d*(x*y*o) +
    (a*b*(t*o*o) + (a*d*(y*o*o) + (b*d*(x*o*o) + a*b*d*(o*o*o))))))) =
    (a+x)*(b+y)*(d+t) := by decide

theorem translate {b : Bool} {f : Check} (hf : Poly b f) (v : V) : Poly b (tr v f) := by
  induction hf with
  | base i j k ok =>
    let a := offset i v
    let u := offset j v
    let d := offset k v
    have pair (s t : I) : Poly b (atom s t c) := .base s t c (Or.inr rfl)
    refine .eqv (.add (.base i j k ok) (.add (.scale a (pair j k))
      (.add (.scale u (pair i k)) (.add (.scale d (pair i j))
      (.add (.scale (a*u) (pair k c)) (.add (.scale (a*d) (pair j c))
      (.add (.scale (u*d) (pair i c)) (.scale (a*u*d) (pair c c))))))))) ?_
    intro x
    have he (l : I) : entry l (plus v x) = offset l v + entry l x :=
      at_shift l v x
    unfold tr atom
    rw [he i, he j, he k]
    exact expand3 a u d (entry i x) (entry j x) (entry k x)
  | add _ _ ih jh => exact .add ih jh
  | scale a _ ih => exact .scale a ih
  | eqv _ eq ih => exact .eqv ih (fun x => eq (plus v x))

abbrev Pair := F × F
abbrev Coeff := Pair × Pair × Pair
def evenPart (p : Pair) (h : Bool) : Pair :=
  if h then (p.1-p.2,p.1+p.2) else p
def evenRow (p : Pair) (r : Row) : F :=
  match r.val with
  | 0 => p.1
  | 1 => p.2
  | 2 => -p.1
  | _ => -p.2
def oddRow (p : Pair) (r : Row) : F :=
  match r.val with
  | 0 => p.1
  | 1 => p.2
  | 2 => p.1+p.2
  | _ => p.1-p.2
def signedTerm (b s : Bool) (x : F) : F :=
  if b then (if s then -x else x) else z

def cell (b : Bool) (p : Coeff) (h : Bool) (r : Row) (s : Bool) : F :=
  evenRow (evenPart p.1 h) r +
    signedTerm b s (oddRow (if h then p.2.2 else p.2.1) r)

abbrev Word := Bool → Row → Bool → F
def word (f : Check) : Word := fun h r s => sumBlock f (point h r s)
def decode (w : Word) : Coeff :=
  let hd h r := w h r false
  let tl h r := w h r true
  let odd h r := tl h r - hd h r
  let even r := -(hd false r + tl false r)
  ((even r0,even r1),(odd false r0,odd false r1),(odd true r0,odd true r1))

def Fits (b : Bool) (f : Check) : Prop :=
   ∃ p : Coeff, ∀ h r s, word f h r s = cell b p h r s

private def works (b : Bool) (i j k : I) : Prop :=
  ∀ h r s, word (atom i j k) h r s =
    cell b (decode (word (atom i j k))) h r s

abbrev i0 : I := ⟨0, by decide⟩
abbrev i1 : I := ⟨1, by decide⟩
abbrev i2 : I := ⟨2, by decide⟩
abbrev i3 : I := ⟨3, by decide⟩
abbrev i4 : I := ⟨4, by decide⟩
def prev (i : I) : I :=
  match i.val with
  | 0 => i4
  | 1 => i0
  | 2 => i1
  | 3 => i2
  | 4 => i3
  | _ => c

theorem rotation (x : V) : rot (rot (rot (rot (rot x)))) = x :=
  (by decide : ∀ a b d e : F, rot (rot (rot (rot (rot (a,b,d,e))))) = (a,b,d,e))
    x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem spinSum (f : Check) (x : V) :
    sumBlock (fun v => f (rot v)) x = sumBlock f x := by
  unfold sumBlock
  dsimp only
  rw [rotation]
  exact (by decide : ∀ a b d e t u : F, a+d+e+t+u+b = a+b+d+e+t+u)
    (f zero) (f x) (f (rot x)) (f (rot (rot x))) (f (rot (rot (rot x))))
    (f (rot (rot (rot (rot x)))))

private theorem spinAtom (i j k : I) (h : Bool) (r : Row) (s : Bool) :
    word (atom i j k) h r s = word (atom (prev i) (prev j) (prev k)) h r s := by
  have e (l : I) (x : V) : entry (prev l) (rot x) = entry l x :=
    (by decide : ∀ u : I, ∀ a b d t : F, entry (prev u) (rot (a,b,d,t)) =
      entry u (a,b,d,t)) l x.1 x.2.1 x.2.2.1 x.2.2.2
  have f (x : V) : atom (prev i) (prev j) (prev k) (rot x) = atom i j k x := by
    unfold atom
    rw [e,e,e]
  unfold word
  rw [← spinSum (atom (prev i) (prev j) (prev k))]
  unfold sumBlock
  dsimp only
  rw [f,f,f,f,f,f]

private def At (b : Bool) (i : I) : Prop :=
  ∀ j k : I, (b=true ∨ k=c) → Fits b (atom i j k)

private theorem carry (b : Bool) (i : I) (hp : At b (prev i)) : At b i := by
  intro j k ok
  have h : b=true ∨ prev k=c := ok.imp_right (congrArg prev)
  obtain ⟨p,hp'⟩ := hp (prev j) (prev k) h
  exact ⟨p, fun a r s => (spinAtom i j k a r s).trans (hp' a r s)⟩

private theorem atoms (b : Bool) (i : I) : At b i := by
  have start (l : I) (hl : l=i0 ∨ l=c) : At b l := by
    intro j k ok
    refine ⟨decode (word (atom l j k)), ?_⟩
    cases b with
    | false =>
      have h : k=c := ok.resolve_left (by decide)
      subst k
      rcases hl with rfl|rfl
      · exact (by unfold works; decide : ∀ u : I, works false i0 u c) j
      · exact (by unfold works; decide : ∀ u : I, works false c u c) j
    | true =>
      rcases hl with rfl|rfl
      · exact (by unfold works; decide : ∀ u v : I, works true i0 u v) j k
      · exact (by unfold works; decide : ∀ u v : I, works true c u v) j k
  have a0 := start i0 (.inl rfl)
  have a1 := carry b i1 a0
  have a2 := carry b i2 a1
  have a3 := carry b i3 a2
  have a4 := carry b i4 a3
  have six : ∀ l : I, l=i0 ∨ l=i1 ∨ l=i2 ∨ l=i3 ∨ l=i4 ∨ l=c := by decide
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact start c (.inr rfl)

def pAdd (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
def pMul (a : F) (p : Pair) : Pair := (a*p.1,a*p.2)
def cAdd (a d : Coeff) : Coeff :=
  (pAdd a.1 d.1,pAdd a.2.1 d.2.1,pAdd a.2.2 d.2.2)
def cMul (a : F) (d : Coeff) : Coeff :=
  (pMul a d.1,pMul a d.2.1,pMul a d.2.2)

private theorem cell_add (b : Bool) (p q : Coeff) (h : Bool) (r : Row) (s : Bool) :
    cell b (cAdd p q) h r s = cell b p h r s + cell b q h r s := by
  have e : ∀ u v w x : F, ∀ t a,
      evenRow (evenPart (pAdd (u,v) (w,x)) t) a =
      evenRow (evenPart (u,v) t) a + evenRow (evenPart (w,x) t) a := by decide
  have o' : ∀ u v w x : F, ∀ a,
      oddRow (pAdd (u,v) (w,x)) a = oddRow (u,v) a + oddRow (w,x) a := by decide
  have l : ∀ b s, ∀ x y : F, signedTerm b s (x+y) =
      signedTerm b s x + signedTerm b s y := by decide
  unfold cell cAdd
  have t (u v : Pair) : oddRow (pAdd u v) r = oddRow u r + oddRow v r :=
    o' u.1 u.2 v.1 v.2 r
  rw [e]
  have h' : (if h then pAdd p.2.2 q.2.2 else pAdd p.2.1 q.2.1) =
      pAdd (if h then p.2.2 else p.2.1) (if h then q.2.2 else q.2.1) := by
    cases h <;> rfl
  dsimp only
  rw [h', t, l, shuffle]

private theorem cell_scale (b : Bool) (a : F) (p : Coeff) (h : Bool) (r : Row) (s : Bool) :
    cell b (cMul a p) h r s = a * cell b p h r s := by
  have e : ∀ l u v : F, ∀ t x,
      evenRow (evenPart (pMul l (u,v)) t) x = l * evenRow (evenPart (u,v) t) x := by decide
  have g : ∀ l u v : F, ∀ t x y,
      signedTerm t y (oddRow (pMul l (u,v)) x) =
        l * signedTerm t y (oddRow (u,v) x) := by decide
  unfold cell cMul
  have h' : (if h then pMul a p.2.2 else pMul a p.2.1) =
      pMul a (if h then p.2.2 else p.2.1) := by cases h <;> rfl
  dsimp only
  rw [h', e, g, distrib]

theorem shape {b : Bool} {f : Check} (hf : Poly b f) : Fits b f := by
  induction hf with
  | base i j k ok => exact atoms b i j k ok
  | @add f' g' _ _ ih jh =>
    obtain ⟨p,ip⟩ := ih
    obtain ⟨q,iq⟩ := jh
    refine ⟨cAdd p q,fun h r s => ?_⟩
    rw [cell_add, ← ip, ← iq]
    unfold word sumBlock
    let u := point h r s
    rw [shuffle (f' zero) (g' zero),
        shuffle (f' zero + f' u) (g' zero + g' u),
        shuffle (f' zero + f' u + f' (rot u)) (g' zero + g' u + g' (rot u)),
        shuffle (f' zero + f' u + f' (rot u) + f' (rot (rot u)))
          (g' zero + g' u + g' (rot u) + g' (rot (rot u))),
        shuffle]
  | scale a _ ih =>
    obtain ⟨p,ip⟩ := ih
    refine ⟨cMul a p,fun h r s => ?_⟩
    rw [cell_scale, ← ip]
    unfold word sumBlock
    rw [distrib,distrib,distrib,distrib,distrib]
  | eqv _ e ih =>
    obtain ⟨p,ip⟩ := ih
    refine ⟨p,fun h r s => ?_⟩
    rw [← ip]
    unfold word sumBlock
    rw [e,e,e,e,e,e]

def loss (x : F) : Nat := if x = z then 1 else 0
def rowLoss (w : Row → Bool → F) (r : Row) : Nat :=
  loss (w r false) + loss (w r true)
def axisLoss (w : Row → Bool → F) : Nat :=
  rowLoss w r0 + rowLoss w r1 + rowLoss w r2 + rowLoss w r3
def misses (v : V) (f : Check) : Nat :=
  let w := word (tr v f)
  axisLoss (w false) + axisLoss (w true)
def price (b : Bool) : Nat := if b then 1 else 4

private theorem axisBound (b : Bool) (x y : Pair) (h : x.1=z ∨ x.2=z) :
    price b ≤ axisLoss (fun r s => evenRow x r + signedTerm b s (oddRow y r)) :=
  (by decide : ∀ t : Bool, ∀ a d e j : F, a=z ∨ d=z →
    price t ≤ axisLoss (fun r s => evenRow (a,d) r + signedTerm t s (oddRow (e,j) r)))
    b x.1 x.2 y.1 y.2 h

private theorem axisEq {w u : Row → Bool → F} (h : ∀ r s, w r s = u r s) :
    axisLoss w = axisLoss u := by
  unfold axisLoss rowLoss
  rw [h,h,h,h,h,h,h,h]

/-- A lower bound at each center; all polynomial coefficients are free. -/
theorem lower {b : Bool} {f : Check} (hf : Poly b f) (v : V) :
    price b ≤ misses v f := by
  obtain ⟨p,e⟩ := shape (translate hf v)
  change price b ≤ axisLoss (word (tr v f) false) + axisLoss (word (tr v f) true)
  rw [axisEq (e false), axisEq (e true)]
  have step (h : Bool) (h0 : (evenPart p.1 h).1=z ∨ (evenPart p.1 h).2=z) :
      price b ≤ axisLoss (cell b p h) :=
    axisBound b (evenPart p.1 h) (if h then p.2.2 else p.2.1) h0
  have key : ∀ a d : F, (a=z ∨ d=z) ∨ (a-d=z ∨ a+d=z) := by decide
  rcases key p.1.1 p.1.2 with H|H
  · exact Nat.le_trans (step false H) (Nat.le_add_right _ _)
  · exact Nat.le_trans (step true H) (Nat.le_add_left _ _)

def tag (v : V) : Bool × Row × Bool :=
  match ((v.1.val*3 + v.2.1.val)*3 + v.2.2.1.val)*3 + v.2.2.2.val with
  | 1 => (false,r0,false)
  | 2 => (false,r0,true)
  | 3 => (false,r1,false)
  | 6 => (false,r1,true)
  | 14 => (false,r2,false)
  | 25 => (false,r2,true)
  | 16 => (false,r3,false)
  | 23 => (false,r3,true)
  | 4 => (true,r0,false)
  | 8 => (true,r0,true)
  | 17 => (true,r1,false)
  | 22 => (true,r1,true)
  | 10 => (true,r2,false)
  | 20 => (true,r2,true)
  | 40 => (true,r3,false)
  | 80 => (true,r3,true)
  | _ => (false,r0,false)

def hit (v : V) : Prop := v = point (tag v).1 (tag v).2.1 (tag v).2.2

/-- Each label gives a nonzero representative, recovered by the inverse
table. No other rotation by one to four steps is a representative. -/
theorem labels : ∀ h r s,
    let v := point h r s
    v ≠ zero ∧ tag v = (h,r,s) ∧ ¬hit (rot v) ∧ ¬hit (rot (rot v)) ∧
      ¬hit (rot (rot (rot v))) ∧ ¬hit (rot (rot (rot (rot v)))) := by
  unfold hit
  decide

theorem coverage (v : V) : v = zero ∨ hit v ∨ hit (rot v) ∨ hit (rot (rot v)) ∨
    hit (rot (rot (rot v))) ∨ hit (rot (rot (rot (rot v)))) := by
  have t : ∀ a b d e : F,
      let x : V := (a,b,d,e)
      x = zero ∨ hit x ∨ hit (rot x) ∨ hit (rot (rot x)) ∨
        hit (rot (rot (rot x))) ∨ hit (rot (rot (rot (rot x)))) := by
    unfold hit
    decide
  exact t v.1 v.2.1 v.2.2.1 v.2.2.2

/-- Coordinate-square sum and its cyclic cubic perturbation. -/
def baseAt (b : Bool) (i j k : I) : Check :=
  fun x => atom i i c x +
    (if b then atom i i j x + atom i i k x else z)

def exampleCheck (b : Bool) : Check :=
  fun x => baseAt b i0 i1 i4 x + baseAt b i1 i2 i0 x +
    baseAt b i2 i3 i1 x + baseAt b i3 i4 i2 x + baseAt b i4 i0 i3 x

private theorem base_poly (b : Bool) (i j k : I) : Poly b (baseAt b i j k) := by
  have p : Poly b (atom i i c) := .base i i c (.inr rfl)
  cases b with
  | false =>
    exact .eqv p (fun x => (by decide : ∀ t : F, t=t+z) (atom i i c x))
  | true =>
    exact .add p (.add (.base i i j (.inl rfl)) (.base i i k (.inl rfl)))

theorem example_poly (b : Bool) : Poly b (exampleCheck b) :=
  .add (.add (.add (.add (base_poly b i0 i1 i4) (base_poly b i1 i2 i0))
    (base_poly b i2 i3 i1)) (base_poly b i3 i4 i2)) (base_poly b i4 i0 i3)

private theorem invariant (b : Bool) (v : V) : exampleCheck b (rot v) = exampleCheck b v :=
  (by decide : ∀ t : Bool, ∀ a d e j : F,
    exampleCheck t (rot (a,d,e,j)) = exampleCheck t (a,d,e,j))
      b v.1 v.2.1 v.2.2.1 v.2.2.2

private theorem spinMiss (b : Bool) (v : V) :
    misses (rot v) (exampleCheck b) = misses v (exampleCheck b) := by
  have linear (x : V) : plus (rot v) (rot x) = rot (plus v x) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (at_shift i4 v x).symm))
  have e (x : V) : tr (rot v) (exampleCheck b) (rot x) = tr v (exampleCheck b) x := by
    unfold tr
    rw [linear, invariant]
  have w (h r s) : word (tr (rot v) (exampleCheck b)) h r s =
      word (tr v (exampleCheck b)) h r s := by
    unfold word
    rw [← spinSum (tr (rot v) (exampleCheck b))]
    unfold sumBlock
    dsimp only
    rw [e,e,e,e,e,e]
  unfold misses
  dsimp only
  rw [axisEq (w false),axisEq (w true)]

private theorem opt_00 : ∀ r s,
    misses (point false r s) (exampleCheck false) = price false := by decide

private theorem opt_01 : ∀ r s,
    misses (point true r s) (exampleCheck false) = price false := by decide

private theorem opt_10 : ∀ r s,
    misses (point false r s) (exampleCheck true) = price true := by decide

private theorem opt_11 : ∀ r s,
    misses (point true r s) (exampleCheck true) = price true := by decide

private theorem point_opt (b h : Bool) : ∀ r s,
    misses (point h r s) (exampleCheck b) = price b := by
  cases b <;> cases h
  · exact opt_00
  · exact opt_01
  · exact opt_10
  · exact opt_11

theorem sharp (b : Bool) (v : V) : misses v (exampleCheck b) = price b := by
  have ok (x : V) (h : hit x) : misses x (exampleCheck b) = price b := by
    unfold hit at h
    exact (congrArg (fun w => misses w (exampleCheck b)) h).trans (point_opt b _ _ _)
  have step (x : V) (h : misses (rot x) (exampleCheck b) = price b) :
      misses x (exampleCheck b) = price b := (spinMiss b x).symm.trans h
  rcases coverage v with h|h|h|h|h|h
  · subst v
    cases b <;> decide
  · exact ok _ h
  · exact step _ (ok _ h)
  · exact step _ (step _ (ok _ h))
  · exact step _ (step _ (step _ (ok _ h)))
  · exact step _ (step _ (step _ (step _ (ok _ h))))

/-- Simultaneous optimum at every center of the 81-point cyclic model. -/
theorem exact_prices :
    (∀ f, Poly true f → ∀ v, 1 ≤ misses v f) ∧
    (∀ f, Poly false f → ∀ v, 4 ≤ misses v f) ∧
    (∃ f, Poly true f ∧ ∀ v, misses v f = 1) ∧
    (∃ f, Poly false f ∧ ∀ v, misses v f = 4) :=
  ⟨fun _ hf => lower hf, fun _ hf => lower hf,
   ⟨exampleCheck true, example_poly true, sharp true⟩,
   ⟨exampleCheck false, example_poly false, sharp false⟩⟩

def sum3 (f : F → Nat) : Nat := f z + f o + f m

def allCenters (f : V → Nat) : Nat :=
  sum3 fun a => sum3 fun b => sum3 fun d => sum3 fun e => f (a,b,d,e)

def total (f : Check) : Nat := allCenters (fun v => misses v f)

private theorem mono3 {f g : F → Nat} (h : ∀ x, f x ≤ g x) : sum3 f ≤ sum3 g :=
  Nat.add_le_add (Nat.add_le_add (h z) (h o)) (h m)

private theorem mono81 {f g : V → Nat} (h : ∀ x, f x ≤ g x) : allCenters f ≤ allCenters g :=
  mono3 fun a => mono3 fun b => mono3 fun d => mono3 fun e => h (a,b,d,e)

private theorem sum_eq {f : Check} {n : Nat} (h : ∀ v, misses v f = n) :
    total f = allCenters (fun _ => n) :=
  Nat.le_antisymm (mono81 (f := fun x => misses x f) (g := fun _ => n)
    (fun v => Nat.le_of_eq (h v))) (mono81 (f := fun _ => n) (g := fun x => misses x f)
    (fun v => Nat.le_of_eq (h v).symm))

/-- Exact numbers of missed blocks among the 81 × 16 center labels. -/
theorem exact_totals :
    (∀ f, Poly true f → 81 ≤ total f) ∧
    (∀ f, Poly false f → 324 ≤ total f) ∧
    (∃ f, Poly true f ∧ total f = 81) ∧
    (∃ f, Poly false f ∧ total f = 324) :=
  ⟨fun f hf => mono81 (f := fun _ => 1) (g := fun x => misses x f) (lower hf),
   fun f hf => mono81 (f := fun _ => 4) (g := fun x => misses x f) (lower hf),
   ⟨exampleCheck true, example_poly true, sum_eq (f := exampleCheck true)
     (n := 1) (sharp true)⟩,
   ⟨exampleCheck false, example_poly false, sum_eq (f := exampleCheck false)
     (n := 4) (sharp false)⟩⟩

end FormalResearch.Discrete.FiveCycle
