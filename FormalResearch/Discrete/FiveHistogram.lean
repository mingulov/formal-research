import FormalResearch.Discrete.FiveExtremes

/-!
The distribution on distinct aggregate vectors, not on polynomial
expressions. Only tables with nine entries are needed: two ternary
coordinates at a time. A separate count handles the slope rank.
-/
namespace FormalResearch.Discrete.FiveHistogram
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum FiveExtremes

abbrev nilPair : Pair := (z,z)
def pairs : List Pair := [(z,z),(z,o),(z,m),(o,z),(o,o),(o,m),(m,z),(m,o),(m,m)]
def weight {α : Type} (l : List α) (g : α → Nat) : Nat := (l.map g).sum
def sum9 (g : Pair → Nat) := weight pairs g

private theorem weight_perm {α : Type} {l h : List α} (p : l.Perm h) (g : α → Nat) :
    weight l g = weight h g := by
  unfold weight
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem sum9_map {α : Type} (f : Pair → α) (g : α → Nat) :
    sum9 (fun p => g (f p)) = weight (pairs.map f) g := by
  unfold sum9 weight
  rw [List.map_map]
  rfl

private theorem sum9_const (n : Nat) : sum9 (fun _ => n) = 9*n := by
  simp only [sum9,weight,pairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem add9 (f g : Pair → Nat) :
    sum9 (fun p => f p + g p) = sum9 f + sum9 g := by
  simp only [sum9,weight,pairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- A single axis, with the mask restricted to the rows where d vanishes.
The mask d=(0,0) leaves all rows. -/
def half (d e q : Pair) : Nat := axisLoss fun r s =>
  if evenRow d r = z then evenRow e r + signedTerm true s (oddRow q r) else o

inductive Bin where
  | zero | split | dense | flat | moving | off
  deriving DecidableEq

def classify (d e : Pair) : Bin :=
  if d = nilPair then
    if e = nilPair then .zero else if e.1=z ∨ e.2=z then .split else .dense
  else if d.1=z then (if e.1=z then .flat else .moving)
  else if d.2=z then (if e.2=z then .flat else .moving)
  else .off

def sample : Bin → List Nat
  | .zero => [2,2,2,2,2,2,2,2,8]
  | .split => [1,1,1,1,4,4,4,4,4]
  | .dense => [0,3,3,3,3,3,3,3,3]
  | .flat => [0,0,0,0,2,2,2,2,4]
  | .moving => [0,1,1,1,1,2,2,2,2]
  | .off => [0,0,0,0,0,0,0,0,0]

def toll (b : Bin) (g : Nat → Nat) : Nat :=
  match b with
  | .zero => 8*g 2 + g 8
  | .split => 4*g 1 + 5*g 4
  | .dense => g 0 + 8*g 3
  | .flat => 4*g 0 + 4*g 2 + g 4
  | .moving => g 0 + 4*g 1 + 4*g 2
  | .off => 9*g 0

private theorem sample_toll (b : Bin) (g : Nat → Nat) : weight (sample b) g = toll b g := by
  cases b <;> simp only [sample,toll,weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  all_goals omega

set_option maxHeartbeats 1200000 in
theorem tally_half (d e : Pair) (g : Nat → Nat) :
    sum9 (fun q => g (half d e q)) = toll (classify d e) g := by
  have h : ∀ i j a b : F, (pairs.map (half (i,j) (a,b))).Perm
      (sample (classify (i,j) (a,b))) := by decide
  rw [sum9_map (half d e) g,weight_perm (h d.1 d.2 e.1 e.2),sample_toll]

def tax (d : Pair) (p : Coeff) : Nat := score (masked (even d) (cell true p))

def axes (d e : Pair) : Bin × Bin :=
  (classify d e, classify (evenPart d true) (evenPart e true))

def bills (g : Nat → Nat) (b : Bin × Bin) : Nat :=
  toll b.1 fun i => toll b.2 fun j => g (i+j)

theorem tally_axes (d e : Pair) (g : Nat → Nat) :
    sum9 (fun x => sum9 fun y => g (tax d (e,x,y))) = bills g (axes d e) := by
  let u := evenPart d true
  let v := evenPart e true
  have h (x y : Pair) : tax d (e,x,y) = half d e x + half u v y := by
    have clean (b r s) : even d b r s = evenRow (evenPart d b) r :=
      (by decide : ∀ i : F, i + z = i) _
    unfold tax score masked
    simp only [clean]
    rfl
  have t (x : Pair) : sum9 (fun y => g (tax d (e,x,y))) =
      toll (classify u v) (fun j => g (half d e x + j)) := by
    simp only [h]
    exact tally_half u v (fun j => g (half d e x + j))
  rw [funext t]
  exact tally_half d e (fun i => toll (classify u v) (fun j => g (i+j)))

def casesFor (d : Pair) : List (Bin × Bin) :=
  if d = nilPair then
    [(.zero,.zero), (.split,.dense), (.split,.dense), (.split,.dense), (.split,.dense),
                    (.dense,.split), (.dense,.split), (.dense,.split), (.dense,.split)]
  else if d.1=z ∨ d.2=z then
    [(.flat,.off), (.flat,.off), (.flat,.off),
     (.moving,.off), (.moving,.off), (.moving,.off),
     (.moving,.off), (.moving,.off), (.moving,.off)]
  else
    [(.off,.flat), (.off,.flat), (.off,.flat),
     (.off,.moving), (.off,.moving), (.off,.moving),
     (.off,.moving), (.off,.moving), (.off,.moving)]

def centers (g : Coeff → Nat) : Nat := sum9 fun e => sum9 fun x => sum9 fun y => g (e,x,y)

theorem tally_centered (d : Pair) (g : Nat → Nat) :
    centers (fun p => g (tax d p)) = weight (casesFor d) (bills g) := by
  have table : ∀ a b : F, (pairs.map (axes (a,b))).Perm (casesFor (a,b)) := by decide
  unfold centers
  rw [funext (fun e => tally_axes d e g), sum9_map, weight_perm (table d.1 d.2)]

theorem static_histogram (g : Nat → Nat) :
    centers (fun p => g (score (cell true p))) =
    32*g 1 + 360*g 4 + 320*g 7 + 16*g 10 + g 16 := by
  have e (p : Coeff) : score (cell true p) = tax nilPair p := by
    apply congrArg score
    funext a r s
    have h : ∀ t j b, even nilPair t j b = z := by decide
    rw [masked,h,if_pos rfl]
  simp only [e]
  rw [tally_centered]
  simp [casesFor,weight,bills,toll]
  omega

theorem moving_histogram (d : Pair) (ne : d ≠ nilPair) (g : Nat → Nat) :
    centers (fun p => g (tax d p)) =
    162*g 0 + 216*g 1 + 324*g 2 + 27*g 4 := by
  rw [tally_centered,casesFor,if_neg ne]
  split <;> simp [weight,bills,toll] <;> omega

abbrev Directions := Row → Pair

def dirs (a b c d : Pair) (i : Row) : Pair :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def grid (g : Directions → Nat) : Nat :=
  sum9 fun a => sum9 fun b => sum9 fun c => sum9 fun d => g (dirs a b c d)

private theorem grid_const (n : Nat) : grid (fun _ => n) = 6561*n := by
  simp only [grid,sum9_const]
  omega

private theorem grid_add (f g : Directions → Nat) :
    grid (fun s => f s + g s) = grid f + grid g := by
  simp only [grid,add9]

def marked (P : Pair → Prop) [DecidablePred P] (u : Directions) (n : Nat) :=
  if ∀ i, P (u i) then n else 0

private theorem marked_total (P : Pair → Prop) [DecidablePred P] (k : Nat)
    (size : ∀ n : Nat, sum9 (fun x => if P x then n else 0) = k*n) (n : Nat) :
    grid (fun u => marked P u n) = k*(k*(k*(k*n))) := by
  have eq (a b c d : Pair) : marked P (dirs a b c d) n =
      if P d then (if P c then (if P b then (if P a then n else 0)
        else 0) else 0) else 0 := by
    have e : (∀ i, P (dirs a b c d i)) ↔ P a ∧ P b ∧ P c ∧ P d := by
      constructor
      · exact fun h => ⟨h r0,h r1,h r2,h r3⟩
      · rintro ⟨a',b',c',d'⟩ i
        have hi : ∀ j : Row, j=r0 ∨ j=r1 ∨ j=r2 ∨ j=r3 := by decide
        rcases hi i with rfl|rfl|rfl|rfl
        · exact a'
        · exact b'
        · exact c'
        · exact d'
    unfold marked
    simp only [e]
    grind
  have fix (x m : Nat) (s : Pair) : m * (if P s then x else 0) =
      if P s then m*x else 0 := by split <;> simp
  simp only [grid,eq,size,fix]

def beam (i : Row) : Pair :=
  match i.val with
  | 0 => (o,z)
  | 1 => (z,o)
  | 2 => (o,o)
  | _ => (o,m)

def fits (i : Row) (p : Pair) : Prop :=
  p = nilPair ∨ p = beam i ∨ p = pMul m (beam i)

instance (i : Row) : DecidablePred (fits i) := fun p => by unfold fits; infer_instance

def dark (u : Directions) (n : Nat) := marked (fun p => p=nilPair) u n

def beams (u : Directions) (w : Row → Nat) :=
  marked (fits r0) u (w r0) + marked (fits r1) u (w r1) +
  marked (fits r2) u (w r2) + marked (fits r3) u (w r3)

def sum4 (w : Row → Nat) := w r0 + w r1 + w r2 + w r3

theorem dark_total (n : Nat) : grid (fun u => dark u n) = n := by
  have h (k : Nat) : sum9 (fun p => if p=nilPair then k else 0) = 1*k := by
    simp [sum9,weight,pairs,nilPair]
  simpa only [dark,Nat.one_mul] using marked_total (fun p => p=nilPair) 1 h n

theorem line_total (i : Row) (n : Nat) : grid (fun u => marked (fits i) u n) = 81*n := by
  have h (k : Nat) : sum9 (fun p => if fits i p then k else 0) = 3*k := by
    have w : ∀ j : Row, (pairs.map (fun p => decide (fits j p))).Perm
        [true,true,true,false,false,false,false,false,false] := by decide
    let pay (t : Bool) := if t then k else 0
    have h := weight_perm (w i) pay
    rw [← sum9_map] at h
    simp [weight,pay] at h
    omega
  rw [marked_total (fits i) 3 h]
  omega

theorem beams_total (w : Row → Nat) :
    grid (fun u => beams u w) = 81 * sum4 w := by
  simp only [beams,grid_add,line_total,sum4]
  omega

private theorem line_of (p : Pair) (ne : p ≠ nilPair) :
    ∃ i, fits i p ∧ ∀ j, fits j p → j=i :=
  (by decide : ∀ a b : F, (a,b) ≠ nilPair →
    ∃ i, fits i (a,b) ∧ ∀ j, fits j (a,b) → j=i) p.1 p.2 ne

private theorem stay_zero {i : Row} {p q : Pair}
    (hp : p ≠ nilPair) (h : fits i p) (e : fits i q) :
    ∀ a r s, even p a r s = z → even q a r s = z :=
  (by decide : ∀ i x y u v, (x,y) ≠ nilPair → fits i (x,y) → fits i (u,v) →
    ∀ a r s, even (x,y) a r s = z → even (u,v) a r s = z) i p.1 p.2 q.1 q.2 hp h e

private theorem transversal {i : Row} {p q : Pair}
    (hp : p ≠ nilPair) (h : fits i p) (e : ¬fits i q) :
    Transverse p q :=
  (by unfold Transverse; decide :
    ∀ i x y u v, (x,y) ≠ nilPair → fits i (x,y) → ¬fits i (u,v) →
    Transverse (x,y) (u,v)) i p.1 p.2 q.1 q.2 hp h e

private theorem mask_eq {i : Row} {p : Pair}
    (hp : p ≠ nilPair) (h : fits i p) (w : Word) :
    masked (even p) w = masked (even (beam i)) w := by
  have iffZ : ∀ j x y, (x,y) ≠ nilPair → fits j (x,y) →
      ∀ a r s, even (x,y) a r s = z ↔ even (beam j) a r s = z := by decide
  funext a r s
  unfold masked
  simp only [iffZ i p.1 p.2 hp h]

private theorem only_beam {u : Directions} {i j : Row}
    (unique : ∀ r, fits r (u i) → r=j) (w : Row → Nat) :
    beams u w = marked (fits j) u (w j) := by
  have mark (r : Row) : marked (fits r) u (w r) =
      if r=j then marked (fits j) u (w j) else 0 := by
    by_cases e : r=j
    · subst r
      rw [if_pos rfl]
    · have h : ¬∀ s, fits r (u s) := fun h => e (unique r (h i))
      unfold marked
      rw [if_neg h,if_neg e]
  rw [beams,mark r0,mark r1,mark r2,mark r3]
  have cases : ∀ x : Row, x=r0 ∨ x=r1 ∨ x=r2 ∨ x=r3 := by decide
  rcases cases j with rfl|rfl|rfl|rfl <;> simp +decide

private theorem all_beams {u : Directions} (h0 : ∀ i, u i = nilPair) (w : Row → Nat) :
    beams u w = sum4 w := by
  have h (i : Row) : ∀ j, fits i (u j) := fun j => Or.inl (h0 j)
  simp [beams,marked,h,sum4]

def cost0 (p : Coeff) := 81 * score (cell true p)
def cost1 (p : Coeff) (i : Row) := 324 + 81 * tax (beam i) p

private theorem parallel_price {f : K → F} {p : Coeff} {u : Directions} {i j : Row}
    (hf : AdditiveDegree 3 f) (hp : profile f 0 = cell true p) (hu : slope f = u)
    (ne : u i ≠ nilPair) (h : fits j (u i)) (same : ∀ t, fits j (u t)) :
    missed f = cost1 p j := by
  have move := slope_moves hf i
  rw [hu] at move
  have fixed (v : K) : stationary f (u i) v = stationary f (u i) 0 := by
    apply congrArg score
    funext a r s
    unfold masked
    split
    · next e =>
      apply lock hf
      intro t
      rw [hu]
      exact stay_zero ne h (same t) a r s e
    · rfl
  rw [fixed_cost hf move ne fixed,stationary,hp,mask_eq ne h]
  rfl

private theorem skew_price {f : K → F} {u : Directions} {i j : Row}
    (hf : AdditiveDegree 3 f) (hu : slope f = u)
    (ne : u i ≠ nilPair) (h : fits j (u i)) (different : ¬∀ t, fits j (u t)) :
    missed f = 432 := by
  obtain ⟨t,ht⟩ := Classical.not_forall.mp different
  have a := slope_moves hf i
  have b := slope_moves hf t
  rw [hu] at a b
  exact cross_cost hf a ne b (transversal ne h ht)

/-- Incidence correction. Zero belongs to all four lines, a rank-one
map to one, and a full-rank map to none. Use a subtraction-free identity. -/
theorem incidence {f : K → F} {p : Coeff} {u : Directions}
    (hf : AdditiveDegree 3 f) (hp : profile f 0 = cell true p) (hu : slope f = u)
    (g : Nat → Nat) :
    g (missed f) + beams u (fun _ => g 432) + dark u (sum4 fun i => g (cost1 p i)) =
    g 432 + beams u (fun i => g (cost1 p i)) + dark u (g (cost0 p) + 3*g 432) := by
  by_cases h0 : ∀ i, u i = nilPair
  · have t := static hf (fun i => (congrFun hu i).trans (h0 i))
    rw [hp] at t
    rw [all_beams h0,all_beams h0,t]
    unfold dark marked
    rw [if_pos h0,if_pos h0]
    simp only [sum4,cost0]
    omega
  · obtain ⟨i,ne⟩ := Classical.not_forall.mp h0
    obtain ⟨j,h,unique⟩ := line_of _ ne
    rw [only_beam unique,only_beam unique]
    unfold dark marked
    rw [if_neg h0,if_neg h0]
    by_cases same : ∀ t, fits j (u t)
    · rw [if_pos same,if_pos same,parallel_price hf hp hu ne h same]
      omega
    · rw [if_neg same,if_neg same,skew_price hf hu ne h same]

def check (p : Coeff) (u : Directions) : K → F := (synth (pack p u)).run

theorem readback (p : Coeff) (u : Directions) :
    profile (check p u) 0 = cell true p ∧ slope (check p u) = u := by
  obtain ⟨f,hf,hp,h⟩ := realize p u
  have c : code (check p u) = code f := by
    rw [check,synth_ok]
    unfold code
    rw [hp,h,unpack]
  have p' := (code_iff (synth _).degree hf).mp c
  refine ⟨(p' 0).trans hp,?_⟩
  refine Eq.trans ?_ h
  funext i
  simp only [check,slope,p']

theorem grid_histogram (p : Coeff) (g : Nat → Nat) :
    grid (fun u => g (missed (check p u))) =
      g (cost0 p) + 80 * sum4 (fun i => g (cost1 p i)) + 6240 * g 432 := by
  have eq (u : Directions) :=
    incidence (f := check p u) (synth _).degree
      (readback p u).1 (readback p u).2 g
  have h := congrArg grid (funext eq)
  simp only [grid_add,beams_total,dark_total,grid_const,sum4] at h
  simp only [sum4]
  omega

private theorem scale9 (n : Nat) (f : Pair → Nat) :
    sum9 (fun p => n*f p) = n * sum9 f := by
  simp only [sum9,weight,pairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.mul_add,Nat.mul_zero]

private theorem centered_add (f g : Coeff → Nat) :
    centers (fun p => f p + g p) = centers f + centers g := by
  simp only [centers,add9]

private theorem centered_mul (n : Nat) (f : Coeff → Nat) :
    centers (fun p => n*f p) = n*centers f := by
  simp only [centers,scale9]

private theorem centered_const (n : Nat) : centers (fun _ => n) = 729*n := by
  simp only [centers,sum9_const]
  omega

def distribution (g : Nat → Nat) : Nat :=
  32*g 81 + 52200*g 324 + 69120*g 405 + 4548960*g 432 + 103680*g 486 +
  320*g 567 + 8640*g 648 + 16*g 810 + g 1296

def integral (g : Nat → Nat) : Nat :=
  centers fun p => grid fun u => g (missed (check p u))

theorem evaluate (g : Nat → Nat) : integral g = distribution g := by
  have s : centers (fun p => g (cost0 p)) =
      32*g 81 + 360*g 324 + 320*g 567 + 16*g 810 + g 1296 :=
    static_histogram (fun n => g (81*n))
  have m (i : Row) : centers (fun p => g (cost1 p i)) =
      162*g 324 + 216*g 405 + 324*g 486 + 27*g 648 :=
    moving_histogram (beam i) ((by decide : ∀ j : Row, beam j ≠ nilPair) i)
      (fun n => g (324+81*n))
  simp only [integral,grid_histogram,sum4,centered_add,centered_mul,
    centered_const,s,m,distribution]
  omega

theorem equal_iff {p q : Coeff} {u v : Directions} :
    aggregate (check p u) = aggregate (check q v) ↔ p = q ∧ u = v := by
  constructor
  · intro e
    have prof : profile (check p u) = profile (check q v) := by
      funext w a r s
      exact congrFun e (w.vec,a,r,s)
    have a := (readback p u).1
    rw [prof,(readback q v).1] at a
    have b := congrArg decode a.symm
    rw [unpack,unpack] at b
    have c : slope (check p u) = slope (check q v) := by
      funext i
      simp only [slope,prof]
    rw [(readback p u).2,(readback q v).2] at c
    exact ⟨b,c⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem complete_code {f : K → F} (hf : AdditiveDegree 3 f) :
    ∃ p u, aggregate (check p u) = aggregate f := by
  let p := decode (profile f 0)
  let u := slope f
  have e : code (check p u) = code f := synth_ok _
  have h := (code_returns (synth _).degree hf).mp e
  exact ⟨p,u,funext fun l => h _ (valid l)⟩

private def cart {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap (fun a => ys.map (fun b => (a,b)))

private theorem cart_mem {α β : Type} {xs : List α} {ys : List β}
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ cart xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem cart_size {α β : Type} (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  unfold cart
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem cart_nd {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  unfold cart
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih nd,?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hy.imp (fun h e => h (congrArg Prod.snd e))
    · intro x h y j e
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨a',ha',m⟩ := List.mem_flatMap.mp j
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp m
      have ea : a = a' := congrArg Prod.fst e
      exact ne (ea.symm ▸ ha')

private theorem weight_cart {α β : Type} (xs : List α) (ys : List β) (w : α × β → Nat) :
    weight (cart xs ys) w = weight xs (fun x => weight ys (fun y => w (x,y))) := by
  unfold weight cart
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, List.map_map]
    rfl

abbrev Params := Coeff × Pair × Pair × Pair × Pair
abbrev Report := Aggregate × Nat

def allParams : List Params :=
  cart (cart pairs (cart pairs pairs)) (cart pairs (cart pairs (cart pairs pairs)))

def readSlope (p : Pair × Pair × Pair × Pair) :=
  dirs p.1 p.2.1 p.2.2.1 p.2.2.2

def draw (p : Params) : Report :=
  let f := check p.1 (readSlope p.2)
  (aggregate f,missed f)

def reports : List Report := allParams.map draw

theorem report_size : reports.length = 4782969 := by
  simp only [reports,List.length_map,allParams,cart_size]
  decide

theorem report_distinct : (reports.map Prod.fst).Nodup := by
  have nd : pairs.Nodup := by decide
  have all : allParams.Nodup :=
    cart_nd (cart_nd nd (cart_nd nd nd)) (cart_nd nd (cart_nd nd (cart_nd nd nd)))
  rw [reports,List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine List.Pairwise.imp ?_ all
  intro x y ne e
  obtain ⟨h,u⟩ := (equal_iff (p := x.1) (q := y.1)
    (u := readSlope x.2) (v := readSlope y.2)).mp e
  exact ne (Prod.ext h (Prod.ext (congrFun u r0) (Prod.ext (congrFun u r1)
    (Prod.ext (congrFun u r2) (congrFun u r3)))))

private theorem report_mem (p : Params) : p ∈ allParams := by
  have h (q : Pair) : q ∈ pairs := (by decide : ∀ a b : F, (a,b) ∈ pairs) q.1 q.2
  exact cart_mem (cart_mem (h _) (cart_mem (h _) (h _)))
      (cart_mem (h _) (cart_mem (h _) (cart_mem (h _) (h _))))

theorem same_cost {f g : K → F} (h : aggregate f = aggregate g) : missed f = missed g := by
  apply List.countP_congr
  intro s hs
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs
  have e : checkSum f (listing l) = checkSum g (listing l) := congrFun h l
  rw [e]

theorem report_iff (w : Aggregate) (n : Nat) :
    (w,n) ∈ reports ↔
    ∃ f : K → F, AdditiveDegree 3 f ∧ aggregate f = w ∧ missed f = n := by
  rw [reports,List.mem_map]
  constructor
  · rintro ⟨p,_,e⟩
    unfold draw at e
    have both := Prod.mk.inj e
    exact ⟨check p.1 (readSlope p.2), (synth (pack p.1 (readSlope p.2))).degree, both⟩
  · rintro ⟨f,hf,rfl,rfl⟩
    obtain ⟨p,u,e⟩ := complete_code hf
    let y : Params := (p,u r0,u r1,u r2,u r3)
    have h : readSlope y.2 = u := by
      funext i
      have hi : ∀ r : Row, r=r0 ∨ r=r1 ∨ r=r2 ∨ r=r3 := by decide
      rcases hi i with rfl|rfl|rfl|rfl <;> rfl
    refine ⟨y,report_mem y,?_⟩
    unfold draw
    rw [h]
    exact Prod.ext e (same_cost e)

private theorem count_weight (l : List Report) (n : Nat) :
    l.countP (fun x => decide (x.2=n)) = weight l (fun x => if x.2=n then 1 else 0) := by
  unfold weight
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons,ih,List.map_cons,List.sum_cons,Nat.add_comm]
    simp only [decide_eq_true_eq]

theorem report_count (n : Nat) :
    reports.countP (fun x => decide (x.2=n)) = distribution (fun t => if t=n then 1 else 0) := by
  rw [count_weight,← evaluate]
  let g (w : Report) := if w.2=n then 1 else 0
  have h : weight reports g = weight allParams (fun x => g (draw x)) := by
    unfold reports weight
    rw [List.map_map]
    rfl
  rw [h]
  simp only [allParams,weight_cart]
  rfl

/-- All distinct aggregate vectors of additive cubics. Each occurs once
with its exact miss count. Multiplicities are counts of vectors, not functions. -/
theorem exact_histogram :
    reports.length = 4782969 ∧ (reports.map Prod.fst).Nodup ∧
    (∀ w n, (w,n) ∈ reports ↔
      ∃ f : K → F, AdditiveDegree 3 f ∧ aggregate f = w ∧ missed f = n) ∧
    (∀ n, reports.countP (fun x => decide (x.2=n)) =
      distribution (fun t => if t=n then 1 else 0)) :=
  ⟨report_size,report_distinct,report_iff,report_count⟩


end FormalResearch.Discrete.FiveHistogram
