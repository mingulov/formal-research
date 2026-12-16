import FormalResearch.Discrete.FiveQuarticSpan

/-!
Nineteen quartic columns and two dual tests. The finite entries are
proposals only. Their values, left inverse, and common-square
obstruction are all checked below by reduction in the kernel.
-/
namespace FormalResearch.Discrete.FiveQuartic
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FiveQuarticSpan

abbrev Slot := Fin 24

inductive Probe where
  | second (i j : Row) (high : Bool)
  | odd (a : Bool) (r : Row)

def address (s : Slot) : Probe :=
  match s.val with
  | 0 => .second r0 r0 false
  | 1 => .second r0 r0 true
  | 2 => .second r0 r1 false
  | 3 => .second r0 r1 true
  | 4 => .second r0 r2 false
  | 5 => .second r0 r2 true
  | 6 => .second r0 r3 false
  | 7 => .second r0 r3 true
  | 8 => .second r1 r1 false
  | 9 => .second r1 r1 true
  | 10 => .second r1 r2 false
  | 11 => .second r1 r2 true
  | 12 => .second r1 r3 false
  | 13 => .second r1 r3 true
  | 14 => .second r2 r2 false
  | 15 => .second r2 r2 true
  | 16 => .second r2 r3 false
  | 17 => .second r2 r3 true
  | 18 => .second r3 r3 false
  | 19 => .second r3 r3 true
  | 20 => .odd false r0
  | 21 => .odd false r1
  | 22 => .odd true r0
  | _ => .odd true r1

def inspect (f : K → F) : Probe → F
  | .second i j b => profile (diff (basis i) (diff (basis j) f)) 0 false
      (if b then r1 else r0) false
  | .odd a r => profile (diff (basis r0) f) 0 a r true -
      profile (diff (basis r0) f) 0 a r false

def probes (f : K → F) (s : Slot) : F := inspect f (address s)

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

theorem probes_add (f g : K → F) :
    probes (fun x => f x + g x) = fun i => probes f i + probes g i := by
  funext i
  unfold probes
  cases address i with
  | second => simp only [inspect,diff_add,prof_add]
  | odd => simp only [inspect,diff_add,prof_add]; grind

theorem probes_mul (a : F) (f : K → F) :
    probes (fun x => a * f x) = fun i => a * probes f i := by
  funext i
  unfold probes
  cases address i with
  | second => simp only [inspect,diff_mul,prof_mul]
  | odd => simp only [inspect,diff_mul,prof_mul]; grind

theorem probes_cubic {f : K → F} (hf : AdditiveDegree 3 f) :
    probes f = fun _ => z := by
  funext s
  unfold probes
  cases address s with
  | second i j b =>
    rw [inspect,at_label]
    exact linear_zero (f := diff (basis i) (diff (basis j) f))
      (hf _ _) (block_return 0 (dir_ne _))
  | odd a r =>
    obtain ⟨p,h⟩ := movement hf (basis r0)
    unfold Moves at h
    rw [inspect,h]
    exact (by decide : ∀ x y : F, ∀ i j, even (x,y) i j true -
      even (x,y) i j false = z) p.1 p.2 a r

def pair {n : Nat} (x y : Fin n → F) : F :=
  ((List.finRange n).map (fun i => x i * y i)).sum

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

private theorem pair_unit {n : Nat} (x : Fin n → F) (k : Fin n) :
    pair x (fun i => if i=k then o else z) = x k := by
  let g (i : Fin n) := x i * (if i=k then o else z)
  have h (l : List (Fin n)) (nd : l.Nodup) :
      (l.map g).sum = if k ∈ l then x k else z := by
    induction l with
    | nil => rfl
    | cons i t ih =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih d]
      by_cases e : i=k
      · subst i
        simp [g,ne]
        exact Lean.Grind.Semiring.mul_one _
      · simp [g,e,Ne.symm e]
        exact (by decide : ∀ a b : F, a*0+b=b) _ _
  exact (h _ (List.nodup_finRange n)).trans (if_pos (List.mem_finRange k))

/-- The first probe is the least significant ternary digit. -/
def expand (a : Nat) (s : Slot) : F :=
  ⟨(a/3^s.val)%3, Nat.mod_lt _ (by decide)⟩

def column (j : Top) : Slot → F :=
  expand <| match j.val with
  | 0 => 132497833504 -- 112000001100000000002011
  | 1 => 156905770546 -- 100110000022000000000021
  | 2 => 188290609941 -- 010100100000220000000002
  | 3 => 271988315644 -- 110002000000001100000222
  | 4 => 188630733853 -- 100001010000000022000002
  | 5 => 263058516409 -- 110000020000000000110122
  | 6 => 258022125063 -- 001022000110000000002022
  | 7 => 146445501825 -- 000100220100100000000211
  | 8 => 254540221542 -- 002210000001001000001022
  | 9 => 219757055607 -- 002002200002020020000012
  | 10 => 136373608710 -- 002200010000010000100111
  | 11 => 258165540657 -- 000010220000000101002022
  | 12 => 255826664280 -- 000022100000000001011022
  | 13 => 19276218 -- 000000001120001100000000
  | 14 => 345088917 -- 000000001001100022000000
  | 15 => 1552896846 -- 000000001100020000110000
  | 16 => 61706205 -- 000000000010220110000000
  | 17 => 517564485 -- 000000000022100001100000
  | _ => 1654907274 -- 000000000000001120110000

def inverse (j : Top) : Slot → F :=
  expand <| match j.val with
  | 0 => 264995614906 -- 122021000000000000001122
  | 1 => 48816996089 -- 210001001012010000002110
  | 2 => 24410993310 -- 001211122021020000001200
  | 3 => 20922724230 -- 020122111012010000000200
  | 4 => 80198060702 -- 211210121012010000002120
  | 5 => 139471377338 -- 200012100000000000001111
  | 6 => 13949155233 -- 000002111012010000001100
  | 7 => 55788553445 -- 210110110000000000001210
  | 8 => 170855936080 -- 121002112021020000001121
  | 9 => 174341238622 -- 122122211012010000002121
  | 10 => 198748730403 -- 000220121012010000000102
  | 11 => 115067386954 -- 101011022021020000000201
  | 12 => 195261945562 -- 102002021012010000002002
  | 13 => 34872376064 -- 212012020211220000001010
  | 14 => 38356694996 -- 210112222212010000002010
  | 15 => 184800221818 -- 122221122210100000002221
  | 16 => 87171060508 -- 121002002102200000001220
  | 17 => 27896163741 -- 002021122211010000002200
  | _ => 191780548023 -- 010200120122111000001002

def dual (b : Bool) : Slot → F := expand (if b then 1524299125 else 1086644255)

theorem columns (j : Top) : probes (basic j) = column j := by
  funext s
  revert j s
  decide

theorem inverse_ok : ∀ i j : Top, pair (inverse i) (column j) =
    (if i=j then o else z) := by decide

theorem dual_ok : ∀ b : Bool, ∀ j : Top, pair (dual b) (column j) = z := by decide

def extract (f : K → F) (i : Top) := pair (inverse i) (probes f)
def restore (f : K → F) (x : K) := pair (fun i => basic i x) (extract f)
def residue (f : K → F) (x : K) := f x + m * restore f x

theorem test_zero {f : K → F} (hf : AdditiveDegree 4 f) (b : Bool) :
    pair (dual b) (probes f) = z := by
  apply quartic_induction (fun g => pair (dual b) (probes g) = z) _ _ _ _ hf
  · intro g hg
    rw [probes_cubic hg,pair_zero]
  · intro i
    rw [columns,dual_ok]
  · intro g h u v
    rw [probes_add,pair_add,u,v]
    decide
  · intro a g u
    rw [probes_mul,pair_mul,u]
    exact (by decide : ∀ a : F, a*z=z) a

private theorem restore_add (f g : K → F) (x : K) :
    restore (fun y => f y + g y) x = restore f x + restore g x := by
  have h : extract (fun y => f y + g y) = (fun j => extract f j + extract g j) := by
    funext j
    rw [extract,probes_add,pair_add]
    rfl
  rw [restore,h,pair_add]
  rfl

private theorem restore_mul (a : F) (f : K → F) (x : K) :
    restore (fun y => a * f y) x = a * restore f x := by
  have h : extract (fun y => a * f y) = (fun j => a * extract f j) := by
    funext j
    rw [extract,probes_mul,pair_mul]
    rfl
  rw [restore,h,pair_mul]
  rfl

private theorem restore_zero {f : K → F} (h : probes f = fun _ => z) :
    residue f = f := by
  have c : extract f = fun _ => z := by
    funext j
    rw [extract,h,pair_zero]
  funext x
  rw [residue,restore,c,pair_zero]
  exact (by decide : ∀ a : F, a + m*z=a) _

theorem restored (i : Top) : restore (basic i) = basic i := by
  have d : extract (basic i) = fun j => if j=i then o else z := by
    funext j
    rw [extract,columns,inverse_ok]
  funext x
  rw [restore,d,pair_unit]

theorem residual_cubic {f : K → F} (hf : AdditiveDegree 4 f) :
    AdditiveDegree 3 (residue f) := by
  apply quartic_induction (fun g => AdditiveDegree 3 (residue g)) _ _ _ _ hf
  · intro g hg
    rwa [restore_zero (probes_cubic hg)]
  · intro i
    have e : residue (basic i) = (fun _ => z) := by
      funext x
      rw [residue,restored]
      exact (by decide : ∀ a : F, a+m*a=z) _
    rw [e]
    exact (degree_iff true _).mp
      (.eqv (.scale z (.base c c c (Or.inr rfl))) (fun _ => rfl))
  · intro g h u v
    have e : residue (fun x => g x + h x) = (fun x => residue g x + residue h x) := by
      funext x
      simp only [residue,restore_add]
      grind
    rw [e]
    exact (degree_iff true _).mp (.add ((degree_iff true _).mpr u) ((degree_iff true _).mpr v))
  · intro a g u
    have e : residue (fun x => a * g x) = (fun x => a * residue g x) := by
      funext x
      simp only [residue,restore_mul]
      grind
    rw [e]
    exact (degree_iff true _).mp (.scale a ((degree_iff true _).mpr u))

theorem static_is_cubic {f : K → F} (hf : AdditiveDegree 4 f)
    (h : constantResponse f) : AdditiveDegree 3 f := by
  have t (u : K) (v : K) (a : Bool) (r : Row) (s : Bool) :
      profile (diff u f) v a r s = z := by
    rw [delta,h (v+u),h v]
    exact (by decide : ∀ x : F, x-x=z) _
  have e : probes f = fun _ => z := by
    funext i
    unfold probes
    cases address i with
    | odd => rw [inspect,t,t]; decide
    | second => rw [inspect,delta,t,t]; decide
  have c := residual_cubic hf
  rwa [restore_zero e] at c

def live : Probe → Bool
  | .odd .. => false
  | .second .. => true

def square (p : Pair) (d : Row → F) : Probe → F
  | .odd .. => z
  | .second i j b => d i * d j * (if b then p.2 else p.1)

private theorem blind : ∀ b : Bool, ∀ s : Slot,
    live (address s) = false → dual b s = z := by decide

theorem square_pair {f : K → F} {p : Pair} {d : K → F}
    (h : ∀ u v, bend f u v = pMul (d u * d v) p) (b : Bool) :
    pair (dual b) (probes f) =
      pair (dual b) (fun s => square p (fun i => d (basis i)) (address s)) := by
  unfold pair
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro s _
  have t := blind b s
  change dual b s * inspect f (address s) =
    dual b s * square p (fun i => d (basis i)) (address s)
  cases e : address s with
  | odd a r =>
    rw [e] at t
    rw [t rfl]
    exact (by decide : ∀ x y : F, z*x=z*y) _ _
  | second i j hi =>
    have curve := h (basis i) (basis j)
    apply congrArg (fun w => dual b s * w)
    cases hi
    · exact congrArg Prod.fst curve
    · exact congrArg Prod.snd curve

def linearWord (v : V) (i : Row) : F :=
  match i.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def tested (p : Pair) (v : V) (b : Bool) :=
  pair (dual b) (fun s => square p (linearWord v) (address s))

theorem anisotropic : ∀ a b x y t u : F,
    tested (a,b) (x,y,t,u) false = z →
    tested (a,b) (x,y,t,u) true = z →
    (a,b) = nilPair ∨ (x,y,t,u) = zero := by decide

private def times (a : F) (u : K) : K :=
  if a=z then 0 else if a=o then u else u+u

private theorem span (x : K) :
    times x.vec.1 (basis r0) + times x.vec.2.1 (basis r1) +
    times x.vec.2.2.1 (basis r2) + times x.vec.2.2.2 (basis r3) = x :=
  (by decide : ∀ a b d e : F, times a (basis r0) + times b (basis r1) +
    times d (basis r2) + times e (basis r3) = ⟨(a,b,d,e)⟩)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

theorem no_square {f : K → F} (hf : AdditiveDegree 4 f) {p : Pair} {d : K → F}
    (ne : p ≠ nilPair) (nonzero : ∃ x, d x = o)
    (add : ∀ u v, d (u+v) = d u + d v)
    (h : ∀ u v, bend f u v = pMul (d u*d v) p) : False := by
  let v : V := (d (basis r0),d (basis r1),d (basis r2),d (basis r3))
  have e : linearWord v = fun i => d (basis i) := by
    funext i
    have hi : ∀ j : Row, j=r0 ∨ j=r1 ∨ j=r2 ∨ j=r3 := by decide
    rcases hi i with rfl|rfl|rfl|rfl <;> rfl
  have t (b : Bool) : tested p v b = z := by
    rw [tested,e,← square_pair h,test_zero hf]
  have vz : v = zero :=
    (anisotropic p.1 p.2 v.1 v.2.1 v.2.2.1 v.2.2.2 (t false) (t true)).resolve_left ne
  have vanish (i : Row) : d (basis i) = z := by
    have ti := congrFun e i
    rw [vz] at ti
    exact ti.symm.trans ((by decide : ∀ i, linearWord zero i=z) i)
  have dz : d 0 = z := by
    have j := add 0 0
    rw [show (0:K)+0=0 by grind] at j
    exact (by decide : ∀ x : F, x=x+x → x=z) _ j
  have cm (a : F) (i : Row) : d (times a (basis i)) = z := by
    unfold times
    split
    · exact dz
    split
    · exact vanish i
    rw [add,vanish]
    decide
  obtain ⟨x,hx⟩ := nonzero
  have q := congrArg d (span x)
  rw [add,add,add,cm,cm,cm,cm,hx] at q
  exact (by decide : z+z+z+z ≠ o) q

theorem below_threshold {f : K → F} (hf : AdditiveDegree 4 f) (h : missed f < 108) :
    AdditiveDegree 3 f := by
  rcases rank_one_or_zero hf h with flat|⟨p,d,ne,nz,add,t⟩
  · exact static_is_cubic hf (small_flat hf (by omega) flat)
  · exact False.elim (no_square hf ne nz add t)

theorem genuine_quartic {f : K → F} (hf : AdditiveDegree 4 f) (h : ¬ AdditiveDegree 3 f) :
    108 ≤ missed f := Nat.le_of_not_gt (fun u => h (below_threshold hf u))

private theorem raise {n : Nat} {f : K → F} (h : Vanishes n f) : Vanishes (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro y x
    change ∀ x, f x = 0 at h
    unfold diff
    rw [h,h]
    decide
  | succ n ih =>
    intro y
    exact ih (h y)

/-- All quartic-or-lower checks miss at least 81 unordered returns.
Every minimizer is already cubic. The number 108 is only a lower
bound for checks of exact degree four. -/
theorem exact_quartic :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ f : K → F, AdditiveDegree 4 f → 81 ≤ missed f) ∧
    (∃ f : K → F, AdditiveDegree 4 f ∧ missed f = 81) ∧
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f → 108 ≤ missed f) ∧
    (∀ f : K → F, AdditiveDegree 4 f ∧ missed f = 81 ↔
      AdditiveDegree 3 f ∧ missed f = 81) := by
  obtain ⟨l,d,c',_,_,_,small⟩ := exact_spectra
  refine ⟨l,d,c',?_,⟨_,raise (CAdd folded sq).degree,ex81⟩,fun _ => genuine_quartic,?_⟩
  · intro f hf
    by_cases h : missed f < 108
    · have t := (small f (below_threshold hf h) (by omega)).1
      omega
    · omega
  · intro f
    constructor
    · rintro ⟨hf,t⟩
      exact ⟨below_threshold hf (by omega),t⟩
    · rintro ⟨hf,t⟩
      exact ⟨raise hf,t⟩


end FormalResearch.Discrete.FiveQuartic
