import FormalResearch.Discrete.FiveSpectrum

/-!
A compressed description of the 1296 responses of a ternary cubic:
three pairs for the centered values and four pairs for the slopes.
Every one of the fourteen scalar parameters can be freely prescribed.
The optimum is much more rigid: one exceptional orbit label and one sign.
-/
namespace FormalResearch.Discrete.FiveExtremes
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum

abbrev Slot := Fin 7
abbrev Code := Slot → Pair

def pack (p : Coeff) (u : Row → Pair) (i : Slot) : Pair :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | 3 => u r0
  | 4 => u r1
  | 5 => u r2
  | _ => u r3

def code (f : K → F) : Code := pack (decode (profile f 0)) (slope f)

theorem unpack (p : Coeff) : decode (cell true p) = p :=
  (by decide : ∀ a b x y u v : F, decode (cell true ((a,b),(x,y),(u,v))) =
    ((a,b),(x,y),(u,v))) p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2

theorem centered {f : K → F} (hf : AdditiveDegree 3 f) :
    profile f 0 = cell true (decode (profile f 0)) := by
  obtain ⟨p,hp⟩ := profile_fits hf
  have h : profile f 0 = cell true p := funext fun i =>
    funext fun r => funext fun s => hp i r s
  rw [h,unpack]

def CScale (a : F) (f : Cubic) : Cubic :=
  ⟨fun x => a * f.value x, .scale a f.valid⟩

private theorem prof_plus (f g : K → F) (v : K) (b : Bool) (r : Row) (s : Bool) :
    profile (fun x => f x + g x) v b r s =
    profile f v b r s + profile g v b r s := by
  simp only [at_label,checkSum]
  grind

private theorem prof_mul (a : F) (f : K → F) (v : K) (b : Bool) (r : Row) (s : Bool) :
    profile (fun x => a * f x) v b r s = a * profile f v b r s := by
  simp only [at_label,checkSum]
  grind

private theorem dec_plus (f g : K → F) :
    decode (profile (fun x => f x + g x) 0) =
    cAdd (decode (profile f 0)) (decode (profile g 0)) := by
  simp only [decode,cAdd,pAdd,prof_plus,Prod.mk.injEq]
  grind

private theorem dec_mul (a : F) (f : K → F) :
    decode (profile (fun x => a * f x) 0) = cMul a (decode (profile f 0)) := by
  simp only [decode,cMul,pMul,prof_mul,Prod.mk.injEq]
  grind

private theorem slope_plus (f g : K → F) (i : Row) :
    slope (fun x => f x + g x) i = pAdd (slope f i) (slope g i) := by
  simp only [slope,pAdd,prof_plus,Prod.mk.injEq]
  grind

private theorem slope_mul (a : F) (f : K → F) (i : Row) :
    slope (fun x => a * f x) i = pMul a (slope f i) := by
  simp only [slope,pMul,prof_mul,Prod.mk.injEq]
  grind

theorem code_add (f g : K → F) (i : Slot) :
    code (fun x => f x + g x) i = pAdd (code f i) (code g i) := by
  simp only [code,dec_plus,pack]
  split <;> first | rfl | exact slope_plus f g _

theorem code_mul (a : F) (f : K → F) (i : Slot) :
    code (fun x => a * f x) i = pMul a (code f i) := by
  simp only [code,dec_mul,pack]
  split <;> first | rfl | exact slope_mul a f _

/-- Sparse unit responses in each coordinate. The first slot records
the even part and the next two the odd parts of the centered word. -/
def pin (i : Slot) (t : Bool) : Cubic :=
  match i.val,t with
  | 0, false =>
      CScale m (term i3 i4 c)
  | 0, true =>
      CScale m (term i2 i4 c)
  | 1, false =>
      CSub (CSub (CAdd (CAdd (CAdd (term i0 i0 i1) (term i0 i0 i3)) (term i0 i2 i2)) (term i1 i2 i2)) (term i0 i3 i3)) (term i3 i3 i4)
  | 1, true =>
      CSub (CSub (CAdd (CAdd (CAdd (term i0 i0 i1) (term i0 i0 i2)) (term i0 i4 i4)) (term i2 i4 i4)) (term i0 i1 i1)) (term i1 i1 i3)
  | 2, false =>
      CSub (CSub (CAdd (term i0 i1 i2) (term i2 i3 i4)) (term i0 i0 i1)) (term i3 i4 i4)
  | 2, true =>
      CAdd (CAdd (CAdd (CAdd (term i0 i0 i1) (term i0 i0 i4)) (term i0 i1 i4)) (term i1 i1 i2)) (term i3 i4 i4)
  | 3, false =>
      CSub (CSub (CAdd (term i0 i1 i1) (term i1 i2 i3)) (term i0 i1 i4)) (term i2 i3 i3)
  | 3, true =>
      CSub (CSub (CAdd (term i0 i2 i2) (term i1 i2 i4)) (term i0 i2 i3)) (term i1 i1 i4)
  | 4, false =>
      CSub (CSub (CAdd (term i0 i0 i1) (term i0 i3 i4)) (term i0 i1 i2)) (term i3 i3 i4)
  | 4, true =>
      CSub (CSub (CAdd (term i0 i2 i4) (term i1 i4 i4)) (term i0 i0 i2)) (term i1 i3 i4)
  | 5, false =>
      CSub (CSub (CAdd (term i0 i3 i4) (term i2 i3 i3)) (term i0 i0 i4)) (term i1 i2 i3)
  | 5, true =>
      CSub (CSub (CAdd (term i0 i0 i2) (term i0 i1 i3)) (term i0 i2 i4)) (term i1 i1 i3)
  | _, false =>
      CSub (CSub (CAdd (term i0 i1 i2) (term i2 i2 i3)) (term i0 i0 i1)) (term i2 i3 i4)
  | _, true =>
      CSub (CSub (CAdd (term i0 i0 i3) (term i0 i2 i4)) (term i0 i1 i3)) (term i2 i4 i4)

def unit (i : Slot) (p : Pair) : Code := fun j => if j=i then p else (z,z)

theorem pin_ok (i : Slot) (t : Bool) :
    code (pin i t).run = unit i (if t then (z,o) else (o,z)) := by
  funext j
  revert i t j
  decide

def single (i : Slot) (p : Pair) : Cubic :=
  CAdd (CScale p.1 (pin i false)) (CScale p.2 (pin i true))

private theorem add_ok (f g : Cubic) (i : Slot) :
    code (CAdd f g).run i = pAdd (code f.run i) (code g.run i) :=
  code_add f.run g.run i

private theorem mul_ok (a : F) (f : Cubic) (i : Slot) :
    code (CScale a f).run i = pMul a (code f.run i) :=
  code_mul a f.run i

theorem single_ok (i : Slot) (p : Pair) :
    code (single i p).run = unit i p := by
  funext j
  simp only [single,add_ok,mul_ok,pin_ok,unit]
  split
  · exact (by decide : ∀ x y : F, pAdd (pMul x (o,z)) (pMul y (z,o)) = (x,y)) p.1 p.2
  · exact (by decide : ∀ x y : F, pAdd (pMul x (z,z)) (pMul y (z,z)) = (z,z)) p.1 p.2

def synth (p : Code) : Cubic :=
  CAdd (CAdd (CAdd (single 0 (p 0)) (single 1 (p 1)))
             (CAdd (single 2 (p 2)) (single 3 (p 3))))
       (CAdd (CAdd (single 4 (p 4)) (single 5 (p 5))) (single 6 (p 6)))

theorem synth_ok (p : Code) : code (synth p).run = p := by
  funext i
  simp only [synth,add_ok,single_ok]
  have left (q : Pair) : pAdd (0,0) q = q :=
    (by decide : ∀ a b : F, pAdd (0,0) (a,b) = (a,b)) q.1 q.2
  have right (q : Pair) : pAdd q (0,0) = q :=
    (by decide : ∀ a b : F, pAdd (a,b) (0,0) = (a,b)) q.1 q.2
  have h : ∀ j : Slot, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [unit,left,right]

theorem realize (p : Coeff) (u : Row → Pair) :
    ∃ f : K → F, AdditiveDegree 3 f ∧ profile f 0 = cell true p ∧ slope f = u := by
  let g := synth (pack p u)
  have h : code g.run = pack p u := synth_ok _
  refine ⟨g.run, g.degree, ?_, ?_⟩
  · rw [centered g.degree]
    exact congrArg (cell true) (Prod.ext (congrFun h 0)
      (Prod.ext (congrFun h 1) (congrFun h 2)))
  · funext i
    have H : ∀ j : Row, j=r0 ∨ j=r1 ∨ j=r2 ∨ j=r3 := by decide
    rcases H i with rfl|rfl|rfl|rfl
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5
    · exact congrFun h 6

theorem all_static (p : Coeff) :
    ∃ f : K → F, AdditiveDegree 3 f ∧ ∀ v : K, profile f v = cell true p := by
  obtain ⟨f,hf,h,u⟩ := realize p (fun _ => (z,z))
  refine ⟨f,hf,fun v => ?_⟩
  rw [← h]
  funext a r s
  apply lock hf
  intro i
  rw [u]
  exact (by decide : ∀ a r s, even (z,z) a r s = z) a r s

private theorem null_word {f : K → F} (hf : AdditiveDegree 3 f)
    (h : ∀ i, code f i = (z,z)) (v : K) (a : Bool) (r : Row) (s : Bool) :
    profile f v a r s = z := by
  have h0 : decode (profile f 0) = ((z,z),(z,z),(z,z)) :=
    Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  have h1 : ∀ j, slope f j = (z,z) := by
    intro j
    have H : ∀ j : Row, j=r0 ∨ j=r1 ∨ j=r2 ∨ j=r3 := by decide
    rcases H j with rfl|rfl|rfl|rfl
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
  have e : ∀ a r s, even (z,z) a r s = z := by decide
  have l : ∀ i, even (slope f i) a r s = z := by
    intro i
    rw [h1]
    exact e _ _ _
  rw [lock hf l v, centered hf, h0]
  exact (by decide : ∀ b i t, cell true ((z,z),(z,z),(z,z)) b i t = z) a r s

/-- Equality of codes is exactly equality of sums on every return. -/
theorem code_iff {f g : K → F} (hf : AdditiveDegree 3 f) (hg : AdditiveDegree 3 g) :
    code f = code g ↔ ∀ v : K, profile f v = profile g v := by
  constructor
  · intro e
    let h := fun x => f x + m * g x
    have hh : AdditiveDegree 3 h :=
      (degree_iff true h).mp (.add ((degree_iff true f).mpr hf)
        (.scale m ((degree_iff true g).mpr hg)))
    have zero_code (i : Slot) : code h i = (z,z) := by
      unfold h
      rw [code_add, code_mul, e]
      exact (by decide : ∀ a b : F, pAdd (a,b) (pMul m (a,b)) = (z,z))
        (code g i).1 (code g i).2
    intro v
    funext a r s
    have l := null_word hh zero_code v a r s
    unfold h at l
    rw [prof_plus,prof_mul] at l
    exact (by decide : ∀ x y : F, x + m*y = z → x = y) _ _ l
  · intro h
    have p : profile f = profile g := funext h
    have s : slope f = slope g := by
      funext i
      simp only [slope,p]
    rw [code,code,p,s]

theorem code_returns {f g : K → F} (hf : AdditiveDegree 3 f) (hg : AdditiveDegree 3 g) :
    code f = code g ↔ ∀ s : Six, Return s → checkSum f s = checkSum g s := by
  rw [code_iff hf hg]
  constructor
  · intro h s hs
    obtain ⟨l,p⟩ := exhaust hs
    have e : checkSum f (listing l) = checkSum g (listing l) := by
      change profile f ⟨l.1⟩ l.2.1 l.2.2.1 l.2.2.2 =
        profile g ⟨l.1⟩ l.2.1 l.2.2.1 l.2.2.2
      rw [h]
    exact (output_perm p (coordinates f)).trans
      (e.trans (output_perm p (coordinates g)).symm)
  · intro h v
    funext a r s
    exact h (listing (v.vec,a,r,s)) (valid _)

/-- A minimizing word has one zero, at label k. The Boolean sign
records the even part at that row. -/
def pattern (k : Key) (negative : Bool) : Coeff :=
  let a := if negative then m else o
  let t := if k.2.2 then a else -a
  let (x,y) : Pair := match k.2.1.val with
    | 0 => (a,z)
    | 1 => (z,a)
    | 2 => (-a,z)
    | _ => (z,-a)
  let q : Pair := match k.2.1.val with
    | 0 => (t,-t)
    | 1 => (t,t)
    | 2 => (z,t)
    | _ => (t,z)
  if k.1 then ((-x-y,x-y),(z,z),q) else ((x,y),q,(z,z))

def response (k : Key) (b : Bool) : Word := cell true (pattern k b)

theorem sharp_pattern (k : Key) (b : Bool) : score (response k b) = 1 :=
  (by decide : ∀ i j t d, score (response (i,j,t) d) = 1) k.1 k.2.1 k.2.2 b

theorem unique_hole (k : Key) (b : Bool) (u : Key) :
    response k b u.1 u.2.1 u.2.2 = z ↔ u = k :=
  (by decide : ∀ a r s t x j v, response (a,r,s) t x j v = z ↔
    (x,j,v) = (a,r,s)) k.1 k.2.1 k.2.2 b u.1 u.2.1 u.2.2

theorem opposite (k : Key) (b : Bool) (u : Key) :
    response k (!b) u.1 u.2.1 u.2.2 = -response k b u.1 u.2.1 u.2.2 :=
  (by decide : ∀ a r s t x j v, response (a,r,s) (!t) x j v =
    -response (a,r,s) t x j v) k.1 k.2.1 k.2.2 b u.1 u.2.1 u.2.2

theorem unique_pattern {k j : Key} {b d : Bool} (h : response k b = response j d) :
    k = j ∧ b = d := by
  have eq := (unique_hole k b k).mpr rfl
  rw [h] at eq
  have kj := (unique_hole j d k).mp eq
  subst j
  unfold response at h
  have same := congrArg decode h
  rw [unpack,unpack] at same
  exact ⟨rfl,(by decide : ∀ a r s b d,
    pattern (a,r,s) b = pattern (a,r,s) d → b = d) k.1 k.2.1 k.2.2 b d same⟩

theorem one_zero (p : Coeff) (h : score (cell true p) = 1) :
    ∃ k : Key, ∃ b : Bool, p = pattern k b := by
  have table : ∀ a b x y u v : F, score (cell true ((a,b),(x,y),(u,v))) = 1 →
      ∃ i j s t, ((a,b),(x,y),(u,v)) = pattern (i,j,s) t := by decide
  obtain ⟨i,j,s,t,e⟩ := table p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 h
  exact ⟨(i,j,s), t, e⟩

def Matches (f : K → F) (k : Key) (b : Bool) : Prop :=
  ∀ v : K, profile f v = response k b

theorem optimal {f : K → F} (hf : AdditiveDegree 3 f) :
    missed f = 81 ↔ ∃ k b, Matches f k b := by
  rw [optimal_iff hf]
  constructor
  · rintro ⟨hc,h⟩
    rw [centered hf] at h
    obtain ⟨k,b,hp⟩ := one_zero _ h
    refine ⟨k,b,fun v => ?_⟩
    rw [hc v, centered hf, hp]
    rfl
  · rintro ⟨k,b,h⟩
    exact ⟨fun v => (h v).trans (h 0).symm, (congrArg score (h 0)).trans (sharp_pattern k b)⟩

theorem every_pattern (k : Key) (b : Bool) :
    ∃ f : K → F, AdditiveDegree 3 f ∧ missed f = 81 ∧ Matches f k b := by
  obtain ⟨f,hf,h⟩ := all_static (pattern k b)
  exact ⟨f,hf,(optimal hf).mpr ⟨k,b,h⟩,h⟩

abbrev Aggregate := Label → F
def aggregate (f : K → F) : Aggregate := fun l => checkSum f (listing l)

def addresses : List (Key × Bool) :=
  [false,true].flatMap fun a => [r0,r1,r2,r3].flatMap fun r =>
    [false,true].flatMap fun s => [false,true].map fun t => ((a,r,s),t)

def row (x : Key × Bool) : Aggregate :=
  fun l => response x.1 x.2 l.2.1 l.2.2.1 l.2.2.2

def catalog : List Aggregate := addresses.map row

theorem no_duplicates : catalog.Nodup := by
  have nd : addresses.Nodup := by decide
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ nd
  intro x y ne e
  have w : response x.1 x.2 = response y.1 y.2 := by
    funext a r s
    exact congrFun e (zero,a,r,s)
  exact ne (Prod.ext (unique_pattern w).1 (unique_pattern w).2)

theorem matches_iff (f : K → F) (k : Key) (b : Bool) :
    Matches f k b ↔ aggregate f = row (k,b) := by
  constructor
  · intro h
    funext l
    change profile f ⟨l.1⟩ l.2.1 l.2.2.1 l.2.2.2 = _
    rw [h]
    rfl
  · intro h v
    funext a r s
    exact congrFun h (v.vec,a,r,s)

/-- Precisely 32 aggregate vectors, not just 32 particular polynomials. -/
theorem catalog_exact :
    catalog.length = 32 ∧ catalog.Nodup ∧
    ∀ w : Aggregate, w ∈ catalog ↔
      ∃ f : K → F, AdditiveDegree 3 f ∧ missed f = 81 ∧ aggregate f = w := by
  refine ⟨by decide,no_duplicates,?_⟩
  intro w
  rw [catalog,List.mem_map]
  constructor
  · rintro ⟨⟨k,b⟩,_,rfl⟩
    obtain ⟨f,hf,c,h⟩ := every_pattern k b
    exact ⟨f,hf,c,(matches_iff _ _ _).mp h⟩
  · rintro ⟨f,hf,c,rfl⟩
    obtain ⟨k,b,h⟩ := (optimal hf).mp c
    have all : ∀ a r s t, ((a,r,s),t) ∈ addresses := by decide
    exact ⟨(k,b),all k.1 k.2.1 k.2.2 b,((matches_iff _ _ _).mp h).symm⟩

theorem missed_class {f : K → F} {k : Key} {b : Bool}
    (h : Matches f k b) (l : Label) :
    checkSum f (listing l) = z ↔ l.2 = k := by
  change profile f ⟨l.1⟩ l.2.1 l.2.2.1 l.2.2.2 = z ↔ _
  rw [h]
  exact unique_hole _ _ _

def joint (f g : K → F) : Nat :=
  enumeration.countP fun s => decide (checkSum f s = z ∧ checkSum g s = z)

/-- The zero sets of any two optimal checks are either equal or disjoint. -/
theorem pair_cost {f g : K → F} {k j : Key} {b t : Bool}
    (hf : AdditiveDegree 3 f) (h : Matches f k b) (e : Matches g j t) :
    joint f g = if k=j then 81 else 0 := by
  unfold joint
  split
  · next q =>
    subst j
    rw [← (optimal hf).mpr ⟨k,b,h⟩]
    apply List.countP_congr
    intro s hs
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs
    simp only [decide_eq_true_eq,missed_class h,missed_class e]
    rw [and_self]
    exact (missed_class h l).symm
  · next q =>
    apply List.countP_eq_zero.mpr
    intro s hs
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs
    simp only [decide_eq_true_eq,missed_class h,missed_class e]
    exact fun u => q (u.1.symm.trans u.2)

theorem perfect_pair :
    ∃ f g : K → F, AdditiveDegree 3 f ∧ AdditiveDegree 3 g ∧
      missed f = 81 ∧ missed g = 81 ∧ joint f g = 0 := by
  obtain ⟨f,hf,cf,u⟩ := every_pattern (false,r0,false) false
  obtain ⟨g,hg,cg,w⟩ := every_pattern (true,r0,false) false
  exact ⟨f,g,hf,hg,cf,cg,(pair_cost hf u w).trans (by decide)⟩

/-- For a pair of minimizing checks, every return is detected unless
the two vectors coincide up to sign. In that case they miss the same 81. -/
theorem two_optimal {f g : K → F} (hf : AdditiveDegree 3 f) (hg : AdditiveDegree 3 g)
    (cf : missed f = 81) (cg : missed g = 81) :
    (joint f g = 81 ∧
      (aggregate f = aggregate g ∨ ∀ l, aggregate f l = -aggregate g l)) ∨
    (joint f g = 0 ∧ ∀ s : Six, Return s → checkSum f s ≠ z ∨ checkSum g s ≠ z) := by
  obtain ⟨k,b,u⟩ := (optimal hf).mp cf
  obtain ⟨j,t,v⟩ := (optimal hg).mp cg
  have e := pair_cost hf u v
  by_cases h : k=j
  · subst j
    refine Or.inl ⟨by rw [e,if_pos rfl],?_⟩
    rw [(matches_iff _ _ _).mp u,(matches_iff _ _ _).mp v]
    by_cases b_eq : b=t
    · exact Or.inl (by rw [b_eq])
    · have flip : b = !t := by cases b <;> cases t <;> simp_all
      rw [flip]
      exact Or.inr (fun l => opposite k t l.2)
  · refine Or.inr ⟨by rw [e,if_neg h],?_⟩
    intro s hs
    obtain ⟨l,p⟩ := exhaust hs
    have transport (y : K → F) : checkSum y s = checkSum y (listing l) :=
      output_perm p (coordinates y)
    rw [transport f,transport g]
    by_cases zero_f : checkSum f (listing l) = z
    · exact Or.inr fun zero_g => h (((missed_class u l).mp zero_f).symm.trans
        ((missed_class v l).mp zero_g))
    · exact Or.inl zero_f


end FormalResearch.Discrete.FiveExtremes
