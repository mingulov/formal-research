import FormalResearch.Discrete.FivePencil

/-!
Move an arbitrary nonzero translation period to the first coordinate.
Multiplication by a nonzero element of the concrete field permutes
both centers and labels. Neither the degree nor the number of missed
unordered returns changes. Seven ternary coordinates then
determine the top degree modulo lower cubics. Negating the output
halves the noncentral code range.
-/
namespace FormalResearch.Discrete.FiveNormalize
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveQuarticSpan FiveQuartic

def rescale (f : K → F) (a : K) (x : K) := f (x*a)

private theorem distribute (x y t : K) : (x+y)*t=x*t+y*t := by grind

theorem rescale_diff (f : K → F) (a u : K) :
    diff u (rescale f a) = rescale (diff (u*a) f) a := by
  funext x
  simp only [diff,rescale,distribute]

private theorem vanishes {n : Nat} {f : K → F} (h : Vanishes n f) (a : K) :
    Vanishes n (rescale f a) := by
  induction n generalizing f with
  | zero => exact fun x => h (x*a)
  | succ n ih =>
    intro u
    rw [rescale_diff]
    exact ih (h (u*a))

theorem undo (f : K → F) {a : K} (n : a≠0) :
    rescale (rescale f a) (inv a) = f := by
  funext x
  unfold rescale
  have e := inv_right n
  rw [show x*inv a*a=x by grind]

theorem degree {d : Nat} {f : K → F} {a : K} (n : a≠0) :
    AdditiveDegree d (rescale f a) ↔ AdditiveDegree d f := by
  constructor
  · intro h
    have t := vanishes h (inv a)
    rwa [undo f n] at t
  · exact fun h => vanishes h a

theorem rotate_keys {a : K} (n : a≠0) :
    ∃ p q : Key → Key, (∀ k j, p k=j ↔ k=q j) ∧
      ∀ k, (dir k * a)^5 = (dir (p k))^5 := by
  have scaled {b : K} (nb : b≠0) (k : Key) : dir k * b ≠ 0 := by
    rw [Ne,product_zero]
    exact not_or_intro (dir_ne k) nb
  have an : inv a≠0 := by
    have t := inv_right n
    intro eq
    rw [eq,Lean.Grind.Semiring.mul_zero] at t
    exact (by decide : (0:K)≠1) t
  let p := fun k => Classical.choose (key_exists (scaled n k))
  let q := fun k => Classical.choose (key_exists (scaled an k))
  have r (k : Key) : (dir k*a)^5 = (dir (p k))^5 :=
    Classical.choose_spec (key_exists (scaled n k))
  have s (k : Key) : (dir k*inv a)^5 = (dir (q k))^5 :=
    Classical.choose_spec (key_exists (scaled an k))
  have ia := inv_right n
  have u (k : Key) : q (p k)=k := by
    apply key_unique
    rw [← s,show (dir (p k)*inv a)^5 = (dir (p k))^5*(inv a)^5 by grind,← r]
    rw [← show ((dir k*a)*inv a)^5 = (dir k*a)^5*(inv a)^5 by grind,
      show dir k*a*inv a=dir k by grind]
  have v (k : Key) : p (q k)=k := by
    apply key_unique
    rw [← r,show (dir (q k)*a)^5 = (dir (q k))^5*a^5 by grind,← s]
    rw [← show ((dir k*inv a)*a)^5 = (dir k*inv a)^5*a^5 by grind,
      show dir k*inv a*a=dir k by grind]
  refine ⟨p,q,?_,r⟩
  intro k j
  constructor
  · intro eq
    rw [← eq,u]
  · intro eq
    rw [eq,v]

theorem transport {a : K} (n : a≠0) {k j : Key} (t : (dir k * a)^5 = (dir j)^5)
    (f : K → F) (v : K) : col (rescale f a) k v = col f j (v*a) := by
  have ne : dir k*a ≠ 0 := by
    rw [Ne,product_zero]
    exact not_or_intro (dir_ne k) n
  have perm : (block (v*a) (dir k*a)).items.Perm (block (v*a) (dir j)).items := by
    apply (List.perm_ext_iff_of_nodup (block_return (v*a) ne).1
      (block_return (v*a) (dir_ne j)).1).mpr
    intro x
    rw [← root,← root,block_form _ ne,block_form _ (dir_ne j),t]
  have e : checkSum f (block (v*a) (dir k*a)) = checkSum f (block (v*a) (dir j)) :=
    output_perm perm (coordinates f)
  change checkSum (rescale f a) (block v (dir k)) = checkSum f (block (v*a) (dir j))
  rw [← e]
  simp only [checkSum,block,rescale,spin_mul,distribute,
    Lean.Grind.Semiring.zero_mul]

theorem mass_rescale (g : K → Nat) {a : K} (n : a≠0) :
    mass (fun x => g (x*a)) = mass g := by
  let b (x y : K) := g y * flag (fun z => x*a=z) y
  have left (x : K) : mass (b x) = g (x*a) := by
    have e : b x = fun y => g (x*a) * flag (fun z => z=x*a) y := by
      funext y
      by_cases h : x*a=y
      · subst y
        simp [b,flag]
      · simp [b,flag,h,Ne.symm h]
    rw [e,mass_scale]
    change g (x*a) * vol (fun z => z=x*a) = g (x*a)
    rw [singleton,Nat.mul_one]
  have right (y : K) : mass (fun x => b x y) = g y := by
    have t := inv_right n
    have e : (fun x => b x y) = fun x => g y * flag (fun z => z=y*inv a) x := by
      funext x
      have p : x*a=y ↔ x=y*inv a := by
        constructor
        · intro h
          rw [← h]
          grind
        · intro h
          rw [h]
          grind
      by_cases h : x*a=y
      · simp [b,flag,h]
        simp [p.mp h]
      · simp [b,flag,h,show x≠y*inv a from fun u => h (p.mpr u)]
    rw [e,mass_scale]
    change g y * vol (fun z => z=y*inv a) = g y
    rw [singleton,Nat.mul_one]
  have e := swap b
  rw [funext left,funext right] at e
  exact e

private def atom (i j : Key) : Nat := if i=j then 1 else 0

private theorem single (i : Key) : tally (atom i) = 1 :=
  (by decide : ∀ h r s, tally (atom (h,r,s)) = 1) i.1 i.2.1 i.2.2

private theorem exchange (f : Key → Key → Nat) :
    tally (fun i => tally (f i)) = tally (fun j => tally (fun i => f i j)) := by
  have inner (b : Key → Key → Nat) :
      tally (fun i => layer (b i) false + layer (b i) true) =
      tally (fun i => layer (b i) false) + tally (fun i => layer (b i) true) :=
    tally_add _ _
  rw [show (fun i => tally (f i)) = (fun i => layer (f i) false + layer (f i) true) from rfl,
    inner]
  simp only [layer,four,tally_add]
  rfl

theorem tally_equiv (g : Key → Nat) {p q : Key → Key} (e : ∀ k j, p k=j ↔ k=q j) :
    tally (fun k => g (p k)) = tally g := by
  let b (k j : Key) := g j * atom (p k) j
  have left (k : Key) : tally (b k) = g (p k) := by
    have t : b k = fun j => g (p k) * atom (p k) j := by
      funext j
      by_cases h : p k=j
      · subst j
        rfl
      · simp [b,atom,h]
    rw [t,tally_scale,single,Nat.mul_one]
  have right (j : Key) : tally (fun k => b k j) = g j := by
    have t : (fun k => b k j) = fun k => g j * atom (q j) k := by
      funext k
      by_cases h : p k=j
      · simp [b,atom,h]
        simp [(e k j).mp h]
      · have v : k≠q j := fun a => h ((e k j).mpr a)
        simp [b,atom,h,Ne.symm v]
    rw [t,tally_scale,single,Nat.mul_one]
  have a := exchange b
  rw [funext left,funext right] at a
  exact a

theorem cost {a : K} (n : a≠0) (f : K → F) : missed (rescale f a) = missed f := by
  obtain ⟨p,q,e,t⟩ := rotate_keys n
  have r (k : Key) : fee (rescale f a) k = fee f (p k) := by
    rw [fee,fee,count_zero,count_zero]
    simp only [transport n (t k)]
    exact mass_rescale (fun y => loss (col f (p k) y)) n
  rw [← total_fee,← total_fee,funext r]
  exact tally_equiv (fee f) e

theorem normalize {f : K → F} {u : K} (n : u≠0) (r : Period f u) :
    ∃ a, a≠0 ∧ Period (rescale f a) (basis r0) := by
  have b : basis r0≠0 := by decide
  let a := inv (basis r0) * u
  have e : basis r0 * a = u := by
    unfold a
    rw [← Lean.Grind.Semiring.mul_assoc,inv_right b,Lean.Grind.Semiring.one_mul]
  have t : a≠0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at e
    exact n e.symm
  obtain ⟨p,q,_,v⟩ := rotate_keys t
  refine ⟨a,t,?_⟩
  intro k x
  rw [transport t (v k),transport t (v k),distribute,e]
  exact r _ _

theorem normalized_reduction :
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f → 234 ≤ missed f) ↔
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f →
      Period f (basis r0) → 234 ≤ missed f) := by
  constructor
  · exact fun h f a b _ => h f a b
  intro h f d n
  apply Nat.le_of_not_gt
  intro s
  obtain ⟨u,ne,p⟩ := FivePencil.period_below d s
  obtain ⟨a,t,y⟩ := normalize ne p
  have e := h (rescale f a) ((degree t).mpr d) (fun w => n ((degree t).mp w)) y
  rw [cost t] at e
  omega


abbrev Seven := F × F × F × F × F × F × F
def origin7 : Seven := (z,z,z,z,z,z,z)

def pick (v : Slot → F) : Seven := (v 13,v 14,v 15,v 16,v 17,v 18,v 19)

def rebuild (p : Seven) (s : Slot) : F :=
  match s.val with
  | 8 => p.2.2.1 - p.2.2.2.1 + p.2.2.2.2.2.2
  | 9 => -p.1 + p.2.2.1 + p.2.2.2.1 - p.2.2.2.2.1 + p.2.2.2.2.2.1 - p.2.2.2.2.2.2
  | 10 => -p.1 - p.2.2.1 + p.2.2.2.1 - p.2.2.2.2.1 - p.2.2.2.2.2.2
  | 11 => -p.1 - p.2.2.2.1 - p.2.2.2.2.2.1
  | 12 => p.2.1 - p.2.2.1 - p.2.2.2.2.1 - p.2.2.2.2.2.1 + p.2.2.2.2.2.2
  | 13 => p.1
  | 14 => p.2.1
  | 15 => p.2.2.1
  | 16 => p.2.2.2.1
  | 17 => p.2.2.2.2.1
  | 18 => p.2.2.2.2.2.1
  | 19 => p.2.2.2.2.2.2
  | _ => z

private def solve (i : Fin 5) (v : Slot → F) : F :=
  match i.val with
  | 0 => -v 2 - v 3 + v 4 + v 5 + v 6 + v 7 + v 15 - v 16 + v 19
  | 1 => -v 0 + v 1 - v 2 + v 3 + v 5 - v 13 + v 15 + v 16 - v 17 + v 18 - v 19
  | 2 => v 0 + v 1 - v 2 + v 3 + v 5 + v 7 - v 13 - v 15 + v 16 - v 17 - v 19
  | 3 => -v 0 - v 2 - v 5 - v 6 + v 7 - v 13 - v 16 - v 18
  | 4 => v 0 + v 1 - v 2 - v 3 - v 5 - v 6 - v 7 + v 14 - v 15 - v 17 - v 18 + v 19
  | _ => z

private def pivot (i : Fin 5) : Slot := ⟨8+i.val,by omega⟩

private theorem solve_add (i : Fin 5) (v w : Slot → F) :
    solve i (fun j => v j + w j) = solve i v + solve i w := by
  rcases (by decide : ∀ s : Fin 5,
    s=⟨0,by decide⟩ ∨ s=⟨1,by decide⟩ ∨ s=⟨2,by decide⟩ ∨
    s=⟨3,by decide⟩ ∨ s=⟨4,by decide⟩) i with rfl|rfl|rfl|rfl|rfl <;>
    simp [solve] <;> grind only

private theorem solve_mul (i : Fin 5) (a : F) (v : Slot → F) :
    solve i (fun j => a * v j) = a * solve i v := by
  rcases (by decide : ∀ s : Fin 5,
    s=⟨0,by decide⟩ ∨ s=⟨1,by decide⟩ ∨ s=⟨2,by decide⟩ ∨
    s=⟨3,by decide⟩ ∨ s=⟨4,by decide⟩) i with rfl|rfl|rfl|rfl|rfl <;>
    simp [solve] <;> grind only

private theorem equations {f : K → F} (hf : AdditiveDegree 4 f) (i : Fin 5) :
    probes f (pivot i) = solve i (probes f) := by
  apply quartic_induction (fun g => probes g (pivot i) = solve i (probes g)) _ _ _ _ hf
  · intro g p
    rw [probes_cubic p]
    exact (by decide : ∀ j : Fin 5, z=solve j (fun _ => z)) _
  · intro j
    rw [columns]
    exact (by decide +kernel : ∀ j : Top, ∀ s : Fin 5, column j (pivot s)=solve s (column j)) j i
  · intro g h a b
    rw [probes_add,solve_add]
    dsimp only
    rw [a,b]
  · intro a g e
    rw [probes_mul,solve_mul]
    exact congrArg (a * ·) e

private theorem base_chart (v : Slot → F)
    (lo : ∀ s : Slot, s.val < 8 → v s = z)
    (hi : ∀ s : Slot, 20 ≤ s.val → v s = z)
    (eq : ∀ i, v (pivot i) = solve i v) : v = rebuild (pick v) := by
  funext s
  rcases (by decide : ∀ s : Slot,
    s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨
    s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨
    s=16 ∨ s=17 ∨ s=18 ∨ s=19 ∨ s=20 ∨ s=21 ∨ s=22 ∨ s=23) s with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lo 0 (by decide)
  · exact lo 1 (by decide)
  · exact lo 2 (by decide)
  · exact lo 3 (by decide)
  · exact lo 4 (by decide)
  · exact lo 5 (by decide)
  · exact lo 6 (by decide)
  · exact lo 7 (by decide)
  · have t := eq 0
    change v 8 = -v 2 - v 3 + v 4 + v 5 + v 6 + v 7 + v 15 - v 16 + v 19 at t
    rw [lo 2 (by decide),lo 3 (by decide),lo 4 (by decide),
      lo 5 (by decide),lo 6 (by decide),lo 7 (by decide)] at t
    change v 8 = v 15 - v 16 + v 19
    grind only
  · have t := eq 1
    change v 9 = -v 0 + v 1 - v 2 + v 3 + v 5 - v 13 + v 15 + v 16 - v 17 + v 18 - v 19 at t
    rw [lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),
      lo 3 (by decide),lo 5 (by decide)] at t
    change v 9 = -v 13 + v 15 + v 16 - v 17 + v 18 - v 19
    grind only
  · have t := eq 2
    change v 10 = v 0 + v 1 - v 2 + v 3 + v 5 + v 7 - v 13 - v 15 + v 16 - v 17 - v 19 at t
    rw [lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),
      lo 3 (by decide),lo 5 (by decide),lo 7 (by decide)] at t
    change v 10 = -v 13 - v 15 + v 16 - v 17 - v 19
    grind only
  · have t := eq 3
    change v 11 = -v 0 - v 2 - v 5 - v 6 + v 7 - v 13 - v 16 - v 18 at t
    rw [lo 0 (by decide),lo 2 (by decide),lo 5 (by decide),
      lo 6 (by decide),lo 7 (by decide)] at t
    change v 11 = -v 13 - v 16 - v 18
    grind only
  · have t := eq 4
    change v 12 = v 0 + v 1 - v 2 - v 3 - v 5 - v 6 - v 7 + v 14 - v 15 - v 17 - v 18 + v 19 at t
    rw [lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),
      lo 3 (by decide),lo 5 (by decide),lo 6 (by decide),lo 7 (by decide)] at t
    change v 12 = v 14 - v 15 - v 17 - v 18 + v 19
    grind only
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hi 20 (by decide)
  · exact hi 21 (by decide)
  · exact hi 22 (by decide)
  · exact hi 23 (by decide)

theorem seven {f : K → F} (hf : AdditiveDegree 4 f) (p : Period f (basis r0)) :
    probes f = rebuild (pick (probes f)) := by
  have step (k : Key) : diff (basis r0) (col f k) = fun _ => z := by
    funext x
    rw [diff,p k x]
    grind
  have second (i j : Row) :
      profile (diff (basis r0) (diff (basis i) f)) 0 false j false=z := by
    change col (diff (basis r0) (diff (basis i) f)) (false,j,false) 0=z
    rw [← col_diff,← col_diff]
    unfold diff
    rw [show (0:K)+basis r0+basis i=0+basis i+basis r0 by grind,
      p _ (0+basis i),p _ 0]
    grind
  have odd0 (a : Bool) (r : Row) :
      profile (diff (basis r0) f) 0 a r true - profile (diff (basis r0) f) 0 a r false=z := by
    change col (diff (basis r0) f) (a,r,true) 0 - col (diff (basis r0) f) (a,r,false) 0=z
    rw [← col_diff,← col_diff,step,step]
    decide
  apply base_chart _ _ _ (equations hf)
  · intro s n
    rcases (by decide : ∀ i : Slot, i.val < 8 →
      i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) s n with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact second r0 r0
    · exact second r0 r1
    · exact second r1 r0
    · exact second r1 r1
    · exact second r2 r0
    · exact second r2 r1
    · exact second r3 r0
    · exact second r3 r1
  · intro s n
    rcases (by decide : ∀ i : Slot, 20 ≤ i.val → i=20 ∨ i=21 ∨ i=22 ∨ i=23) s n with
      rfl|rfl|rfl|rfl
    · exact odd0 false r0
    · exact odd0 false r1
    · exact odd0 true r0
    · exact odd0 true r1

private theorem pair_null {n : Nat} (x : Fin n → F) :
    pair x (fun _ => z) = z := by
  unfold pair
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem cubic_iff {f : K → F} (hf : AdditiveDegree 4 f) (p : Period f (basis r0)) :
    AdditiveDegree 3 f ↔ pick (probes f) = origin7 := by
  constructor
  · intro h
    rw [probes_cubic h]
    rfl
  intro h
  have e : probes f = fun _ => z := by
    rw [seven hf p,h]
    funext i
    exact (by decide : ∀ i : Slot, rebuild origin7 i=z) _
  have r : extract f = fun _ => z := by
    funext i
    rw [extract,e,pair_null]
  have a : residue f = f := by
    funext x
    rw [residue,restore,r,pair_null]
    grind
  have t := residual_cubic hf
  rwa [a] at t


theorem same_seven {f g : K → F} (hf : AdditiveDegree 4 f) (hg : AdditiveDegree 4 g)
    (pf : Period f (basis r0)) (pg : Period g (basis r0)) :
    pick (probes f) = pick (probes g) ↔ AdditiveDegree 3 (fun x => f x-g x) := by
  constructor
  · intro e
    have a : probes f = probes g := by
      rw [seven hf pf,e]
      exact (seven hg pg).symm
    have t : restore f = restore g := by
      funext x
      unfold restore extract
      rw [a]
    have eq : (fun x => f x-g x) = (fun x => residue f x + m * residue g x) := by
      funext x
      rw [residue,residue,t]
      exact (by decide : ∀ x y w : F, x-y=x+m*w+m*(y+m*w)) _ _ _
    rw [eq]
    exact (degree_iff true _).mp (.add ((degree_iff true _).mpr (residual_cubic hf))
      (.scale m ((degree_iff true _).mpr (residual_cubic hg))))
  · intro e
    have a := probes_cubic e
    have t : (fun x => f x-g x) = (fun x => f x + m * g x) :=
      funext fun x => (by decide : ∀ a b : F, a-b=a+m*b) _ _
    rw [t,probes_add,probes_mul] at a
    apply congrArg pick
    funext i
    exact (by decide : ∀ a b : F, a+m*b=z → a=b) _ _ (congrFun a i)

def trit (a : F) : Nat := (a+o).val

def number (p : Seven) : Nat :=
  729*trit p.1 + 243*trit p.2.1 + 81*trit p.2.2.1 + 27*trit p.2.2.2.1 +
    9*trit p.2.2.2.2.1 + 3*trit p.2.2.2.2.2.1 + trit p.2.2.2.2.2.2

def digit (a : Nat) : F := ⟨(a + 2)%3,Nat.mod_lt _ (by decide)⟩

def unpack (a : Nat) : Seven :=
  (digit (a/729),digit (a/243),digit (a/81),digit (a/27),
    digit (a/9),digit (a/3),digit a)

private theorem step_number (n : Nat) (a : F) :
    digit (3*n+trit a) = a ∧ (3*n+trit a)/3=n := by
  have t : trit a < 3 := (by decide : ∀ a, trit a < 3) _
  have e : digit (3*n+trit a) = digit (trit a) := by
    unfold digit
    apply Fin.ext
    dsimp only
    omega
  rw [e]
  exact ⟨(by decide : ∀ x, digit (trit x)=x) _,by omega⟩

theorem number_left (p : Seven) : unpack (number p) = p := by
  obtain ⟨a,b,c,d,u,v,w⟩ := p
  let n0 := 3*0 + trit a
  let n1 := 3*n0 + trit b
  let n2 := 3*n1 + trit c
  let n3 := 3*n2 + trit d
  let n4 := 3*n3 + trit u
  let n5 := 3*n4 + trit v
  let n6 := 3*n5 + trit w
  have h0 := step_number 0 a
  have h1 := step_number n0 b
  have h2 := step_number n1 c
  have h3 := step_number n2 d
  have h4 := step_number n3 u
  have h5 := step_number n4 v
  have h6 := step_number n5 w
  have e : number (a,b,c,d,u,v,w) = n6 := by dsimp only [number]; omega
  rw [e,unpack]
  have j (n : Nat) : n/3/3/3/3/3/3=n/729 ∧ n/3/3/3/3/3=n/243 ∧
      n/3/3/3/3=n/81 ∧ n/3/3/3=n/27 ∧ n/3/3=n/9 := by
    simp [Nat.div_div_eq_div_mul]
  obtain ⟨e0,e1,e2,e3,e4⟩ := j n6
  rw [← e0,← e1,← e2,← e3,← e4]
  unfold n6
  rw [h6.1,h6.2]
  unfold n5
  rw [h5.1,h5.2]
  unfold n4
  rw [h4.1,h4.2]
  unfold n3
  rw [h3.1,h3.2]
  unfold n2
  rw [h2.1,h2.2]
  unfold n1
  rw [h1.1,h1.2]
  exact congrArg (fun x : F => (x,b,c,d,u,v,w)) h0.1

def shiftSign (f : K → F) (x : K) := m * f x

private theorem shifted {n : Nat} {f : K → F} (e : Vanishes n f) :
    Vanishes n (shiftSign f) := by
  induction n generalizing f with
  | zero =>
    intro x
    change ∀ x, f x=0 at e
    rw [shiftSign,e]
    decide
  | succ n ih =>
    intro u
    have t : diff u (shiftSign f) = shiftSign (diff u f) := by
      funext x
      unfold diff shiftSign
      grind
    rw [t]
    exact ih (e u)

theorem sign_col (f : K → F) (k : Key) (x : K) :
    col (shiftSign f) k x = m * col f k x := by
  simp only [col,at_label,checkSum,shiftSign]
  grind

theorem sign_cost (f : K → F) : missed (shiftSign f) = missed f := by
  have a : fee (shiftSign f) = fee f := by
    funext k
    rw [fee,fee,count_zero,count_zero]
    simp only [sign_col,(by decide : ∀ x : F, loss (m*x)=loss x)]
  rw [← total_fee,← total_fee,a]

def code (f : K → F) := number (pick (probes f))

theorem opposite (f : K → F) : code f + code (shiftSign f) = 2186 := by
  unfold code shiftSign
  rw [probes_mul]
  have e (i : Slot) : trit (probes f i) + trit (m*probes f i) = 2 :=
    (by decide : ∀ a : F, trit a + trit (m*a)=2) _
  have a := e 13
  have b := e 14
  have c := e 15
  have d := e 16
  have g := e 17
  have h := e 18
  have i := e 19
  dsimp only [number,pick]
  omega

theorem code_iff {f : K → F} (hf : AdditiveDegree 4 f) (p : Period f (basis r0)) :
    code f = 1093 ↔ AdditiveDegree 3 f := by
  rw [cubic_iff hf p]
  constructor
  · intro t
    change number (pick (probes f)) = 1093 at t
    rw [← number_left (pick (probes f)),t]
    decide
  · intro t
    rw [code,t]
    decide

theorem code_complete {f g : K → F} (hf : AdditiveDegree 4 f) (hg : AdditiveDegree 4 g)
    (pf : Period f (basis r0)) (pg : Period g (basis r0)) :
    code f = code g ↔ AdditiveDegree 3 (fun x => f x-g x) := by
  rw [← same_seven hf hg pf pg]
  constructor
  · intro t
    exact (number_left _).symm.trans ((congrArg unpack t).trans (number_left _))
  · exact congrArg number

/-- A global bound at 234 is equivalent to checking a single period
and at most 1,093 leading codes. Lower-degree terms remain arbitrary. -/
theorem code_reduction :
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f → 234 ≤ missed f) ↔
    (∀ f : K → F, AdditiveDegree 4 f → Period f (basis r0) → code f < 1093 →
      234 ≤ missed f) := by
  rw [normalized_reduction]
  constructor
  · intro h f a p t
    exact h f a (fun u => Nat.ne_of_lt t ((code_iff a p).mpr u)) p
  · intro h f a b p
    have t : code f ≠ 1093 := fun u => b ((code_iff a p).mp u)
    by_cases q : code f < 1093
    · exact h f a p q
    · have e := opposite f
      have u : Period (shiftSign f) (basis r0) := by
        intro k x
        rw [sign_col,sign_col,p]
      have w := h (shiftSign f) (shifted a) u (by omega)
      rwa [sign_cost] at w


/-- Every hypothetical strict counterexample has a representative with
the same miss count, a specified nonzero period, and one of the listed
leading codes. The lower-degree part is not enumerated here. -/
theorem counterexample {f : K → F} (hf : AdditiveDegree 4 f)
    (nf : ¬ AdditiveDegree 3 f) (small : missed f < 234) :
    ∃ (g : K → F) (i : Fin 1093), AdditiveDegree 4 g ∧ ¬ AdditiveDegree 3 g ∧
      missed g = missed f ∧ Period g (basis r0) ∧ probes g = rebuild (unpack i.val) := by
  obtain ⟨u,ne,p⟩ := FivePencil.period_below hf small
  obtain ⟨a,t,y⟩ := normalize ne p
  let v := rescale f a
  have d : AdditiveDegree 4 v := (degree t).mpr hf
  have n : ¬ AdditiveDegree 3 v := fun w => nf ((degree t).mp w)
  have b : code v ≠ 1093 := fun w => n ((code_iff d y).mp w)
  have c : missed v = missed f := cost t _
  have e : ∃ g, AdditiveDegree 4 g ∧ Period g (basis r0) ∧ code g < 1093 ∧
      missed g = missed f := by
    by_cases q : code v < 1093
    · exact ⟨v,d,y,q,c⟩
    · have s := opposite v
      refine ⟨shiftSign v,shifted d,?_,by omega,(sign_cost v).trans c⟩
      intro k x
      rw [sign_col,sign_col]
      exact congrArg (m * ·) (y k x)
  obtain ⟨g,hg,w,l,q⟩ := e
  refine ⟨g,⟨code g,l⟩,hg,fun r => Nat.ne_of_lt l ((code_iff hg w).mpr r),q,w,?_⟩
  change probes g = rebuild (unpack (number (pick (probes g))))
  rw [number_left]
  exact seven hg w

end FormalResearch.Discrete.FiveNormalize
