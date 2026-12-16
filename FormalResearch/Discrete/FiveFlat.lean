import FormalResearch.Discrete.FiveQuartic
import FormalResearch.Discrete.FiveWitness

/-!
In the flat case (zero quadratic response pencil) the first
differences have four odd coordinates. For a genuine quartic each
odd unit vector occurs. At most two columns can be stationary, and
the resulting minimum of 378 is attained. The interpolation
rows and inverse table are checked, not assumed.
-/
namespace FormalResearch.Discrete.FiveFlat
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FiveQuarticSpan FiveQuartic

def Flat (f : K → F) := ∀ u v, bend f u v = nilPair

def high (i : Row) : Bool := decide (2 ≤ i.val)
def side (i : Row) : Row := if i.val%2=0 then r0 else r1

def oddAt (f : K → F) (u : K) (i : Row) : F :=
  let w := profile (diff u f) 0
  w (high i) (side i) true - w (high i) (side i) false

def seed (f : K → F) : V :=
  let o := oddAt f (basis r0)
  (o r0, o r1, o r2, o r3)

def strip (v : V) (s : Slot) : F :=
  match address s with
  | .second .. => z
  | .odd a r => if a then (if r=r0 then v.2.2.1 else v.2.2.2)
            else (if r=r0 then v.1 else v.2.1)

/-- Flatness means precisely that each of the sixteen response
columns is affine in the center of the return. -/
theorem flat_iff {f : K → F} (hf : AdditiveDegree 4 f) :
    Flat f ↔ ∀ k : Key, AdditiveDegree 1 (col f k) := by
  constructor
  · intro h k u v x
    rw [col_bend hf,h]
    exact (by decide : ∀ a r s, even nilPair a r s = z) _ _ _
  · intro h u v
    have e (r : Row) : diff u (diff v (col f (false,r,false))) 0 = z :=
      h (false,r,false) v u 0
    have t (r : Row) : even (bend f u v) false r false = z := by
      rw [← col_bend hf (false,r,false) u v 0]
      exact e r
    exact (by decide : ∀ a b : F, even (a,b) false r0 false = z →
      even (a,b) false r1 false = z → (a,b) = nilPair)
      (bend f u v).1 (bend f u v).2 (t r0) (t r1)

theorem flat_probes {f : K → F} (h : Flat f) : probes f = strip (seed f) := by
  funext s
  have valid : ∀ s : Slot, (match address s with
      | .second .. => true
      | .odd _ r => decide (r=r0 ∨ r=r1)) = true := by decide
  have t := valid s
  unfold probes strip
  cases e : address s with
  | second i j b =>
    have p := h (basis i) (basis j)
    cases b
    · exact congrArg Prod.fst p
    · exact congrArg Prod.snd p
  | odd a r =>
    rw [e] at t
    change decide (r=r0 ∨ r=r1) = true at t
    rcases of_decide_eq_true t with rfl|rfl <;> cases a <;> rfl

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


theorem seed_ne {f : K → F} (hf : AdditiveDegree 4 f) (flat : Flat f)
    (hc : ¬ AdditiveDegree 3 f) : seed f ≠ zero := by
  intro hz
  have d : probes f = fun _ => z := by
    rw [flat_probes flat,hz]
    funext s
    exact (by decide : ∀ t, strip zero t = z) s
  have c : extract f = fun _ => z := by
    funext i
    rw [extract,d,pair_zero]
  have e : residue f = f := by
    funext x
    rw [residue,restore,c,pair_zero]
    exact (by decide : ∀ a : F, a + m*z=a) _
  apply hc
  simpa only [e] using residual_cubic hf

private theorem prof_add (f g : K → F) (a : Bool) (r : Row) (s : Bool) :
    profile (fun x => f x + g x) 0 a r s =
    profile f 0 a r s + profile g 0 a r s := by
  simp only [at_label,checkSum]
  grind

private theorem prof_mul (t : F) (f : K → F) (a : Bool) (r : Row) (s : Bool) :
    profile (fun x => t * f x) 0 a r s = t * profile f 0 a r s := by
  simp only [at_label,checkSum]
  grind

private theorem diff_add (u : K) (f g : K → F) :
    diff u (fun x => f x + g x) = (fun x => diff u f x + diff u g x) := by
  funext x
  unfold diff
  grind

private theorem diff_mul (t : F) (u : K) (f : K → F) :
    diff u (fun x => t * f x) = (fun x => t * diff u f x) := by
  funext x
  unfold diff
  grind


def entryCode (j i : Row) : Nat :=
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

def weights (j i : Row) := expand (entryCode j i)

set_option maxHeartbeats 1000000 in
private theorem entries :
    ∀ k : Top, ∀ j i : Row,
    oddAt (basic k) (basis j) i = pair (weights j i) (column k) := by decide +kernel

theorem recover {f : K → F} (hf : AdditiveDegree 4 f) (j i : Row) :
    oddAt f (basis j) i = pair (weights j i) (probes f) := by
  apply quartic_induction
    (fun g => oddAt g (basis j) i = pair (weights j i) (probes g)) _ _ _ _ hf
  · intro g hg
    rw [probes_cubic hg,pair_zero]
    obtain ⟨p,h⟩ := movement hg (basis j)
    unfold Moves at h
    simp only [oddAt,h]
    exact (by decide : ∀ x y : F, ∀ a r,
      even (x,y) a r true - even (x,y) a r false = z) p.1 p.2 _ _
  · intro k
    rw [columns,entries]
  · intro g r a b
    rw [probes_add,pair_add,← a,← b]
    simp only [oddAt,diff_add,prof_add]
    grind
  · intro t g a
    rw [probes_mul,pair_mul,← a]
    simp only [oddAt,diff_mul,prof_mul]
    grind

private theorem step {f : K → F} (hf : AdditiveDegree 4 f) (flat : Flat f)
    (u v : K) (i : Row) :
    oddAt f (u+v) i = oddAt f u i + oddAt f v i := by
  have shift (k : Key) (x : K) :
      col f k x = col f k 0 + col (diff x f) k 0 := by
    simpa only [show (0:K)+x=x by grind] using straight hf flat x k 0
  have plus (s : Bool) :
      profile (diff (u+v) f) 0 (high i) (side i) s =
      profile (diff u f) 0 (high i) (side i) s +
        profile (diff v f) 0 (high i) (side i) s := by
    let k : Key := (high i,side i,s)
    have e := shift k (u+v)
    rw [straight hf flat v k u,shift k u] at e
    change col (diff (u+v) f) k 0 = col (diff u f) k 0 + col (diff v f) k 0
    grind
  simp only [oddAt,plus]
  grind

private def times (a : F) (u : K) : K := if a=z then 0 else if a=o then u else u+u

private theorem linear {f : K → F} (hf : AdditiveDegree 4 f) (flat : Flat f)
    (a : F) (u : K) (i : Row) :
    oddAt f (times a u) i = a * oddAt f u i := by
  have e := step hf flat 0 0 i
  rw [show (0:K)+0=0 by grind] at e
  rcases (by decide : ∀ x : F, x=z ∨ x=o ∨ x=m) a with rfl|rfl|rfl
  · change oddAt f 0 i = 0 * _
    grind
  · change oddAt f u i = 1 * _
    grind
  · change oddAt f (u+u) i = 2 * _
    rw [step hf flat]
    grind

private def inverseWords : List Nat :=
  [0, 37990945, 26557148, 20936265, 17074453, 11097520, 41852838, 5640656, 32553773,
   18076414, 33526552, 11357038, 13438336, 19243836, 21629127, 20626437, 42014016, 14128039,
   31369832, 8335766, 23937857, 39100866, 7333022, 21847221, 7546994, 42704673, 38408670,
   752001, 30208574, 2621487, 3622071, 12258526, 25372964, 15912745, 9239360, 34900432,
   17924470, 32394800, 16915408, 36297877, 35396146, 28773494, 40101126, 2780802, 40853010,
   18826111, 4949927, 10347814, 28404437, 39850347, 37088845, 23026302, 26711855, 6643346,
   1442649, 4532199, 15222790, 29522543, 24628370, 12099238, 1929624, 34210018, 8554058,
   31215638, 6326957, 9663646, 41011569, 13285690, 37300297, 36080242, 25807451, 19936518,
   30524963, 33299123, 16231312, 22806588, 23716986, 3783465, 27718163, 14479816, 27559676]

private def key (v : V) : Nat :=
  v.1.val + 3*v.2.1.val + 9*v.2.2.1.val + 27*v.2.2.2.val

private def cofactor (v : V) (i j : Row) : F :=
  let n := inverseWords[key v]?.getD 0
  ⟨(n / 3^(4*i.val+j.val))%3,Nat.mod_lt _ (by decide)⟩

private def unit (k : Row) : V := (basis k).vec

private def tap (j i k : Row) : F :=
  ⟨(entryCode j i / 3^(20+k.val))%3,Nat.mod_lt _ (by decide)⟩

private def matrix (v : V) (j i : Row) :=
  v.1 * tap j i r0 + v.2.1 * tap j i r1 +
  v.2.2.1 * tap j i r2 + v.2.2.2 * tap j i r3

private theorem reduce_matrix (v : V) (j i : Row) :
    pair (weights j i) (strip v) = matrix v j i := by
  have e : strip v = fun s =>
      v.1 * strip (unit r0) s + v.2.1 * strip (unit r1) s +
      v.2.2.1 * strip (unit r2) s + v.2.2.2 * strip (unit r3) s := by
    funext s
    exact (by decide +kernel : ∀ a b d e : F, ∀ s : Slot,
      strip (a,b,d,e) s = a * strip (unit r0) s + b * strip (unit r1) s +
          d * strip (unit r2) s + e * strip (unit r3) s)
      v.1 v.2.1 v.2.2.1 v.2.2.2 s
  have t : ∀ a b c : Row, pair (weights a b) (strip (unit c)) = tap a b c :=
    by decide +kernel
  rw [e,pair_add,pair_add,pair_add,pair_mul,pair_mul,pair_mul,pair_mul,t,t,t,t]
  rfl
private def action (v : V) (i k : Row) : F :=
  cofactor v i r0 * matrix v r0 k + cofactor v i r1 * matrix v r1 k +
  cofactor v i r2 * matrix v r2 k + cofactor v i r3 * matrix v r3 k

set_option maxHeartbeats 1500000 in
private theorem check_inverse : ∀ a b x y : F, (a,b,x,y) ≠ zero →
    ∀ i k : Row, action (a,b,x,y) i k = if k=i then o else z := by decide +kernel

/-- Any of the four odd unit coordinates can be forced by translating.
The even pair is not prescribed. -/
theorem isolate {f : K → F} (hf : AdditiveDegree 4 f) (h : Flat f)
    (hc : ¬ AdditiveDegree 3 f) (i : Row) :
    ∃ u : K, ∀ k : Row, oddAt f u k = if k=i then o else z := by
  let v := seed f
  let t (j : Row) := times (cofactor v i j) (basis j)
  refine ⟨t r0 + t r1 + t r2 + t r3,?_⟩
  intro k
  have ne : v ≠ zero := seed_ne hf h hc
  have e : action v i k = if k=i then o else z :=
    check_inverse v.1 v.2.1 v.2.2.1 v.2.2.2 ne i k
  simp only [step hf h,t,linear hf h,recover hf,flat_probes h,reduce_matrix]
  exact e

def pulse (i : Row) (p : Pair) : Word :=
  let v := (basis i).vec
  cell true (p,(v.1,v.2.1),(v.2.2.1,v.2.2.2))

private theorem decode_odd : ∀ a b x y u v : F, ∀ k : Row,
    let w := cell true ((a,b),(x,y),(u,v))
    w (high k) (side k) true - w (high k) (side k) false = linearWord (x,y,u,v) k :=
  by decide +kernel

theorem has_pulse {f : K → F} (hf : AdditiveDegree 4 f) (h : Flat f)
    (hc : ¬ AdditiveDegree 3 f) (i : Row) :
    ∃ u : K, ∃ p : Pair, profile (diff u f) 0 = pulse i p := by
  obtain ⟨u,hu⟩ := isolate hf h hc i
  obtain ⟨⟨⟨a,b⟩,⟨x,y⟩,⟨s,t⟩⟩,p⟩ := profile_fits (f := diff u f) (hf u)
  have step' (j : Row) : linearWord (x,y,s,t) j = linearWord (basis i).vec j := by
    have r := hu j
    simp only [oddAt,p] at r
    exact (decode_odd a b x y s t j).symm.trans
      (r.trans ((by decide : ∀ i j : Row, (if j=i then o else z) =
        linearWord (basis i).vec j) i j))
  have e : (x,y,s,t) = (basis i).vec :=
    Prod.ext (step' r0) (Prod.ext (step' r1) (Prod.ext (step' r2) (step' r3)))
  refine ⟨u,(a,b),?_⟩
  unfold pulse
  rw [← e]
  exact funext fun a => funext fun b => funext fun c => p a b c

def overlap (w v : Word) (k : Key) : Nat :=
  loss (w k.1 k.2.1 k.2.2) * loss (v k.1 k.2.1 k.2.2)

-- With both odd axes tested, at most two columns can be stationary.
private theorem half : ∀ i : Bool, ∀ a b c d : F,
    let g := overlap (pulse (if i then r2 else r0) (a,b))
      (pulse (if i then r3 else r1) (c,d))
    layer g i ≤ 2 ∧ (layer g i = 2 → layer g (!i) = 0) := by decide +kernel

private theorem layer_min (a : Bool) (g h : Key → Nat) :
    layer (fun k => min (g k) (h k)) a ≤ layer g a ∧
    layer (fun k => min (g k) (h k)) a ≤ layer h a := by
  have mono {u v : Key → Nat} (e : ∀ k, u k ≤ v k) : layer u a ≤ layer v a := by
    have p (i : Row) : u (a,i,false) + u (a,i,true) ≤ v (a,i,false) + v (a,i,true) :=
      Nat.add_le_add (e _) (e _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p _) (p _)) (p _)) (p _)
  exact ⟨mono (fun k => Nat.min_le_left _ _),mono (fun k => Nat.min_le_right _ _)⟩

theorem quiet (a b c d : Pair) :
    tally (fun k => min (overlap (pulse r0 a) (pulse r1 b) k)
      (overlap (pulse r2 c) (pulse r3 d) k)) ≤ 2 := by
  let g := overlap (pulse r0 a) (pulse r1 b)
  let h := overlap (pulse r2 c) (pulse r3 d)
  have x : layer g false ≤ 2 ∧ (layer g false = 2 → layer g true = 0) :=
    half false a.1 a.2 b.1 b.2
  have y : layer h true ≤ 2 ∧ (layer h true = 2 → layer h false = 0) :=
    half true c.1 c.2 d.1 d.2
  have l := layer_min false g h
  have r := layer_min true g h
  change tally (fun k => min (g k) (h k)) ≤ 2
  unfold tally
  omega

def priceAt (f : K → F) (k : Key) := mass fun x => loss (col f k x)

theorem sum_prices (f : K → F) : tally (priceAt f) = missed f := by
  rw [← mass_cost]
  change _ = mass (fun x => tally (fun k => loss (col f k x)))
  simp only [tally,layer,four,mass_add,priceAt]

theorem moving {f : K → F} (hf : AdditiveDegree 4 f) (h : Flat f)
    (u : K) (k : Key) (ne : col (diff u f) k 0 ≠ z) : priceAt f k = 27 := by
  let g (x : K) := loss (col f k x)
  have e : ray u g = fun _ => 1 := by
    funext x
    unfold ray g
    rw [straight hf h u k (x+u),straight hf h u k x]
    exact (by decide : ∀ a b : F, b ≠ z →
      loss a + loss (a+b) + loss (a+b+b) = 1) _ _ ne
  have r := mass_ray u g
  rw [e,mass_const] at r
  change mass g = 27
  omega

theorem flat_bound {f : K → F} (hf : AdditiveDegree 4 f) (h : Flat f)
    (hc : ¬ AdditiveDegree 3 f) : 378 ≤ missed f := by
  obtain ⟨u,a,ha⟩ := has_pulse hf h hc r0
  obtain ⟨v,b,hb⟩ := has_pulse hf h hc r1
  obtain ⟨w,c,hd⟩ := has_pulse hf h hc r2
  obtain ⟨y,d,he⟩ := has_pulse hf h hc r3
  let zc (k : Key) := min (overlap (pulse r0 a) (pulse r1 b) k)
      (overlap (pulse r2 c) (pulse r3 d) k)
  have pointwise (k : Key) : 27 ≤ priceAt f k + 27 * zc k := by
    by_cases p : priceAt f k = 27
    · omega
    have t (x : K) : col (diff x f) k 0 = z :=
      Classical.byContradiction fun e => p (moving hf h x k e)
    have x := t u
    have y' := t v
    have z' := t w
    have w' := t y
    unfold col at x y' z' w'
    unfold zc overlap
    rw [← ha,← hb,← hd,← he,x,y',z',w']
    exact Nat.le_add_left 27 _
  have e : tally (fun k => priceAt f k + 27 * zc k) = tally (priceAt f) + 27*tally zc := by
    simp only [tally,layer,four]
    omega
  have w0 := tally_mono pointwise
  rw [e,sum_prices] at w0
  have hq : tally zc ≤ 2 := quiet a b c d
  change 432 ≤ missed f + 27*tally zc at w0
  omega


private theorem span_zero (g : K → Pair)
    (add : ∀ u v, g (u+v) = pAdd (g u) (g v))
    (b : ∀ i : Row, g (basis i) = nilPair) (u : K) : g u = nilPair := by
  have z0 : g 0 = nilPair := by
    have e := add 0 0
    rw [show (0:K)+0=0 by grind] at e
    exact (by decide : ∀ x y : F, (x,y)=pAdd (x,y) (x,y) → (x,y)=nilPair)
      (g 0).1 (g 0).2 e
  have eq (a : F) (i : Row) : g (times a (basis i)) = nilPair := by
    rcases (by decide : ∀ x : F, x=z ∨ x=o ∨ x=m) a with rfl|rfl|rfl
    · exact z0
    · exact b i
    · change g (basis i + basis i) = nilPair
      rw [add,b]
      rfl
  have e : times u.vec.1 (basis r0) + times u.vec.2.1 (basis r1) +
      times u.vec.2.2.1 (basis r2) + times u.vec.2.2.2 (basis r3) = u :=
    (by decide : ∀ a b c d : F, times a (basis r0) + times b (basis r1) +
      times c (basis r2) + times d (basis r3) = ⟨(a,b,c,d)⟩)
      u.vec.1 u.vec.2.1 u.vec.2.2.1 u.vec.2.2.2
  exact (congrArg g e.symm).trans (by rw [add,add,add,eq,eq,eq,eq]; rfl)

theorem flat_of_basis {f : K → F} (hf : AdditiveDegree 4 f)
    (h : ∀ i j : Row, bend f (basis i) (basis j) = nilPair) : Flat f := by
  intro u v
  apply span_zero (fun x => bend f x v) (fun x y => bend_add hf x y v) _ u
  intro i
  exact span_zero (bend f (basis i)) (bend_add' hf (basis i)) (h i) v

def first : Cubic :=
  CAdd (CAdd (CSub (term i0 i3 i3) (term i0 i1 i1))
    (CSub (CAdd (term i1 i2 i2) (term i1 i2 i3)) (term i1 i3 i3)))
    (CAdd (CSub (term i2 i2 i3) (term i2 i3 i3)) (term i2 i4 c))
def second : Cubic := CSub (term i1 i1 i3) (term i2 i2 i3)
def exampleCheck (x : K) := first.run x * x.vec.1 + (second.run x * x.vec.2.2.2 + 0)

theorem example_degree : AdditiveDegree 4 exampleCheck :=
  FiveWitness.affine_step (n := 4) (p := fun x => x.vec.1) first.degree
    (FiveWitness.affine_step (n := 4) (p := fun x => x.vec.2.2.2) second.degree
      (g := fun _ => 0) (by intro _ _ _ _ _ _; rfl) (fun x => x.vec.2.2.2)
      (by intro _ _; rfl)) (fun x => x.vec.1) (by intro _ _; rfl)

private def table (v : V) : F :=
  let n := 27*v.1.val + 9*v.2.1.val + 3*v.2.2.1.val + v.2.2.2.val
  ⟨(408206440535648643475962717208712285295 / 3^n)%3, Nat.mod_lt _ (by decide)⟩

private theorem tab_ok : exampleCheck = asField table := by
  funext u
  exact (by decide +kernel : ∀ a b d e : F,
    exampleCheck ⟨(a,b,d,e)⟩ = table (a,b,d,e))
    u.vec.1 u.vec.2.1 u.vec.2.2.1 u.vec.2.2.2

theorem example_count : missed exampleCheck = 378 := by
  rw [missed_total,tab_ok]
  decide +kernel

theorem example_flat : Flat exampleCheck := by
  apply flat_of_basis example_degree
  rw [tab_ok]
  decide +kernel

theorem example_genuine : ¬ AdditiveDegree 3 exampleCheck := by
  intro h
  have e := (cubic_spectrum 378).mp ⟨exampleCheck,h,example_count⟩
  unfold Candidate at e
  omega

/-- For exact-degree-four checks with zero quadratic response part,
the minimum is 378 out of all 1,296 unordered field returns. -/
theorem exact_flat :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f →
      (∀ k, AdditiveDegree 1 (col f k)) → 378 ≤ missed f) ∧
    (∃ f : K → F, AdditiveDegree 4 f ∧ ¬ AdditiveDegree 3 f ∧
      (∀ k, AdditiveDegree 1 (col f k)) ∧ missed f = 378) := by
  obtain ⟨l,d,e,_⟩ := exact_spectra
  exact ⟨l,d,e,fun _ hf hc h => flat_bound hf ((flat_iff hf).mpr h) hc,
    exampleCheck,example_degree,example_genuine,(flat_iff example_degree).mp example_flat,example_count⟩

end FormalResearch.Discrete.FiveFlat
