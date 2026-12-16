import FormalResearch.Discrete.FivePolar

/-!
Incidence bounds for the four radicals in the pencil of ternary
response forms. A product bound is sharp only when the corresponding
two radicals span the whole space. In that case the remaining two
radicals collapse to the common intersection.
-/
namespace FormalResearch.Discrete.FiveIntersection
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum FivePlane FivePolar

noncomputable def fibre (P Q : K → Prop) (x : K) : Nat :=
  mass (fun y => flag P y * flag Q (x-y))

def Split (P Q : K → Prop) (x : K) := ∃ y, P y ∧ Q (x-y)

theorem sum_fibre (P Q : K → Prop) : mass (fibre P Q) = vol P * vol Q := by
  unfold fibre
  rw [swap (fun x y => flag P y * flag Q (x-y))]
  have e (y : K) : mass (fun x => flag P y * flag Q (x-y)) = vol Q * flag P y := by
    rw [mass_scale]
    have t : (fun x => flag Q (x-y)) = (fun x => flag Q (x+(-y))) := by
      funext x
      rw [show x-y=x+(-y) by grind]
    rw [t,mass_shift,Nat.mul_comm]
    rfl
  rw [funext e,mass_scale,Nat.mul_comm]
  rfl

theorem fibre_size {P Q R : K → Prop} (hp : Subspace P) (hq : Subspace Q)
    (inter : ∀ x, R x ↔ P x ∧ Q x) {x : K} (sp : Split P Q x) :
    fibre P Q x = vol R := by
  obtain ⟨a,p,q⟩ := sp
  have e : (fun y => flag P y * flag Q (x-y)) = fun y => flag R (y+(-a)) := by
    funext y
    have t : R (y+(-a)) ↔ P y ∧ Q (x-y) := by
      rw [inter,show y+(-a)=y-a by grind]
      constructor
      · rintro ⟨h,k⟩
        have j := hp.add h p
        have l := hq.sub q k
        rw [show y-a+a=y by grind] at j
        rw [show x-a-(y-a)=x-y by grind] at l
        exact ⟨j,l⟩
      · rintro ⟨h,k⟩
        have l := hq.sub q k
        rw [show x-a-(x-y)=y-a by grind] at l
        exact ⟨hp.sub h p,l⟩
    by_cases u : P y <;> by_cases v : Q (x-y) <;> simp [flag,t,u,v]
  rw [fibre,e,mass_shift]
  rfl

theorem fibre_empty {P Q : K → Prop} {x : K} (sp : ¬ Split P Q x) :
    fibre P Q x = 0 := by
  have e : (fun y => flag P y * flag Q (x-y)) = fun _ => 0 := by
    funext y
    by_cases p : P y
    · have q : ¬ Q (x-y) := fun h => sp ⟨y,p,h⟩
      simp [flag,q]
    · simp [flag,p]
  rw [fibre,e,mass_const]

theorem incidence {P Q R : K → Prop} (hp : Subspace P) (hq : Subspace Q)
    (inter : ∀ x, R x ↔ P x ∧ Q x) :
    vol P * vol Q ≤ 81 * vol R ∧
      (vol P * vol Q = 81 * vol R → ∀ x, Split P Q x) := by
  have ub (x : K) : fibre P Q x ≤ vol R := by
    by_cases s : Split P Q x
    · exact Nat.le_of_eq (fibre_size hp hq inter s)
    · rw [fibre_empty s]
      exact Nat.zero_le _
  have e := mass_mono ub
  rw [sum_fibre,mass_const] at e
  refine ⟨e,?_⟩
  intro eq x
  apply Classical.byContradiction
  intro sp
  have t := positive ((inter 0).mpr ⟨hp.origin,hq.origin⟩)
  have r (y : K) : fibre P Q y + flag (fun a => a=x) y ≤ vol R := by
    by_cases u : y=x
    · subst y
      simpa [fibre_empty sp,flag] using t
    · simpa [flag,u] using ub y
  have w := mass_mono r
  rw [mass_add,sum_fibre,mass_const] at w
  change vol P * vol Q + vol (fun a => a=x) ≤ 81 * vol R at w
  rw [singleton,eq] at w
  omega

def direction (k : Key) : Row :=
  if k.1 then (if k.2.1.val%2=0 then r2 else r3)
  else if k.2.1.val%2=0 then r0 else r1

def sample (i : Row) : Key :=
  (decide (2 ≤ i.val),if i.val%2=0 then r0 else r1,false)

def atDir (p : Pair) (i : Row) : F :=
  even p (sample i).1 (sample i).2.1 (sample i).2.2

def part (f : K → F) (i : Row) := Radical (col f (sample i))
def core (f : K → F) (u : K) := ∀ v, bend f v u = nilPair

theorem part_iff {f : K → F} (hf : AdditiveDegree 4 f) (i : Row) (u : K) :
    part f i u ↔ ∀ v, atDir (bend f v u) i = z := by
  unfold part Radical atDir
  simp only [col_bend hf]

theorem direction_zero (k : Key) (p : Pair) : even p k.1 k.2.1 k.2.2 = z ↔ atDir p (direction k) = z :=
    (by decide +kernel : ∀ a b : F, ∀ h : Bool, ∀ i : Row, ∀ s : Bool,
      even (a,b) h i s = z ↔ atDir (a,b) (direction (h,i,s)) = z) _ _ _ _ _

theorem part_radical {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) :
    Radical (col f k) = part f (direction k) := by
  funext u
  apply propext
  rw [part_iff hf]
  unfold Radical
  simp only [col_bend hf,direction_zero]

theorem core_le {f : K → F} (hf : AdditiveDegree 4 f)
    {u : K} (hu : core f u) (i : Row) : part f i u := by
  rw [part_iff hf]
  intro v
  rw [hu v]
  exact (by decide : ∀ j, atDir nilPair j = z) _

theorem separate {i j : Row} {p : Pair} (ne : i ≠ j)
    (h : atDir p i = z) (t : atDir p j = z) : p = nilPair :=
  (by decide +kernel : ∀ a b : F, ∀ i j : Row, i≠j →
    atDir (a,b) i = z → atDir (a,b) j = z → (a,b) = nilPair) p.1 p.2 i j ne h t

theorem inter {f : K → F} (hf : AdditiveDegree 4 f) {i j : Row} (ne : i ≠ j)
    (u : K) : core f u ↔ part f i u ∧ part f j u := by
  constructor
  · exact fun h => ⟨core_le hf h i,core_le hf h j⟩
  · rintro ⟨a,b⟩ v
    exact separate ne ((part_iff hf _ _).mp a v) ((part_iff hf _ _).mp b v)

theorem part_subspace (f : K → F) (i : Row) : Subspace (part f i) :=
  radical_subspace _

theorem core_subspace {f : K → F} (hf : AdditiveDegree 4 f) : Subspace (core f) := by
  have e := inter hf (show r0≠r1 by decide)
  have h := part_subspace f r0
  have t := part_subspace f r1
  constructor
  · exact (e _).mpr ⟨h.origin,t.origin⟩
  · intro u v a b
    exact (e _).mpr ⟨h.add ((e _).mp a).1 ((e _).mp b).1,
      t.add ((e _).mp a).2 ((e _).mp b).2⟩
  · intro u v a b
    exact (e _).mpr ⟨h.sub ((e _).mp a).1 ((e _).mp b).1,
      t.sub ((e _).mp a).2 ((e _).mp b).2⟩

theorem orthogonal {f : K → F} (hf : AdditiveDegree 4 f)
    {i j : Row} (ne : i ≠ j) {u v : K} (a : part f i u) (b : part f j v) :
    bend f u v = nilPair := by
  apply separate ne
  · rw [bend_swap]
    exact (part_iff hf _ _).mp a v
  · exact (part_iff hf _ _).mp b u

theorem maximal_pair {f : K → F} (hf : AdditiveDegree 4 f)
    {i j : Row} (ne : i ≠ j) :
    vol (part f i) * vol (part f j) ≤ 81 * vol (core f) ∧
    (vol (part f i) * vol (part f j) = 81 * vol (core f) →
      ∀ k, i≠k → j≠k → part f k = core f) := by
  obtain ⟨le,h⟩ := incidence (part_subspace f i) (part_subspace f j) (inter hf ne)
  refine ⟨le,?_⟩
  intro eq k a b
  funext u
  apply propext
  refine ⟨?_,fun t => core_le hf t k⟩
  intro t v
  obtain ⟨x,p,q⟩ := h eq v
  have e := bend_add hf x (v-x) u
  rw [show x+(v-x)=v by grind,orthogonal hf a p t,orthogonal hf b q t] at e
  exact e.trans (by decide)


def tariff (r : Nat) : Nat := if r≤1 then 21 else if r≤3 then 18 else if r≤9 then 9 else 0
noncomputable def cost (f : K → F) (i : Row) := tariff (vol (part f i))

theorem column_bound {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) :
    cost f (direction k) ≤ fee f k := by
  unfold cost fee
  rw [← part_radical hf]
  have t := floors (quadratic hf k)
  unfold tariff
  split
  · exact t.1 (by assumption)
  split
  · exact t.2.1 (by assumption)
  split
  · exact t.2.2 (by assumption)
  · exact Nat.zero_le _

theorem tally_dir (b : Row → Nat) :
    tally (fun k => b (direction k)) = 4 * four b := by
  change (b r0+b r0+(b r1+b r1)+(b r0+b r0)+(b r1+b r1)) +
    (b r2+b r2+(b r3+b r3)+(b r2+b r2)+(b r3+b r3)) = 4 * (b r0+b r1+b r2+b r3)
  omega

theorem floor_sum {f : K → F} (hf : AdditiveDegree 4 f) :
    4 * four (cost f) ≤ missed f := by
  have t := tally_mono (column_bound hf)
  rwa [total_fee,tally_dir] at t

private abbrev room (r a b c d : Nat) :=
  a*b ≤ 81*r ∧ (a*b = 81*r → c=r ∧ d=r)

private abbrev box (r a b c d : Nat) :=
  room r a b c d ∧ room r a c b d ∧ room r a d b c ∧
  room r b c a d ∧ room r b d a c ∧ room r c d a b

private def size (i : Fin 5) : Nat := 3 ^ i.val

private theorem palette (f : K → F) (i : Row) : ∃ s, vol (part f i) = size s := by
  rcases dimensions (part_subspace f i) with t|t|t|t|t
  · exact ⟨0,t⟩
  · exact ⟨1,t⟩
  · exact ⟨2,t⟩
  · exact ⟨3,t⟩
  · exact ⟨4,t⟩

set_option synthInstance.maxSize 1000 in
private theorem corners : ∀ i j k l : Fin 5, let a := size i; let b := size j
    let c := size k; let d := size l
    let n := tariff a + tariff b + tariff c + tariff d
    (box 1 a b c d → 60 ≤ n) ∧
    (box 3 a b c d → 45 ≤ n ∨ (a=9 ∧ b=9 ∧ c=9 ∧ d=9)) := by
  decide +kernel

private theorem pattern {f : K → F} (hf : AdditiveDegree 4 f) :
    (vol (core f) = 1 → 60 ≤ four (cost f)) ∧
    (vol (core f) = 3 → 45 ≤ four (cost f) ∨ ∀ i, vol (part f i) = 9) := by
  have e {i j k l : Row} (a : i≠j) (b : i≠k) (c : i≠l) (d : j≠k) (t : j≠l) :
      room (vol (core f)) (vol (part f i)) (vol (part f j))
        (vol (part f k)) (vol (part f l)) := by
    obtain ⟨h,g⟩ := maximal_pair hf a
    exact ⟨h,fun eq => ⟨congrArg vol (g eq k b d),congrArg vol (g eq l c t)⟩⟩
  have t : box (vol (core f)) (vol (part f r0)) (vol (part f r1))
      (vol (part f r2)) (vol (part f r3)) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply e <;> decide
  obtain ⟨i,a⟩ := palette f r0
  obtain ⟨j,b⟩ := palette f r1
  obtain ⟨k,c⟩ := palette f r2
  obtain ⟨l,d⟩ := palette f r3
  have eq := corners i j k l
  dsimp only at eq
  rw [← a,← b,← c,← d] at eq
  constructor
  · intro q
    rw [q] at t
    exact eq.1 t
  · intro q
    rw [q] at t
    rcases eq.2 t with h|⟨u,v,w,x⟩
    · exact Or.inl h
    · right
      intro y
      rcases (by decide : ∀ i : Row, i=r0 ∨ i=r1 ∨ i=r2 ∨ i=r3) y with rfl|rfl|rfl|rfl
      · exact u
      · exact v
      · exact w
      · exact x

theorem trivial_core {f : K → F} (hf : AdditiveDegree 4 f) (h : vol (core f)=1) :
    240 ≤ missed f :=
  Nat.le_trans (Nat.mul_le_mul_left 4 ((pattern hf).1 h)) (floor_sum hf)

theorem escape {f : K → F} (h : ∀ i, vol (part f i)=9) :
    ∃ u : K, ∀ i, ¬ part f i u := by
  apply Classical.byContradiction
  intro bad
  have e (x : K) : 1 ≤ flag (part f r0) x + flag (part f r1) x +
      flag (part f r2) x + flag (part f r3) x := by
    have t : ∃ i, part f i x :=
      Classical.byContradiction (fun p => bad ⟨x,fun i r => p ⟨i,r⟩⟩)
    obtain ⟨i,u⟩ := t
    have r : flag (part f i) x=1 := by simp [flag,u]
    rcases (by decide : ∀ i : Row, i=r0 ∨ i=r1 ∨ i=r2 ∨ i=r3) i with rfl|rfl|rfl|rfl <;> omega
  have t := mass_mono e
  rw [mass_const,mass_add,mass_add,mass_add] at t
  change 81*1 ≤ vol (part f r0) + vol (part f r1) +
      vol (part f r2) + vol (part f r3) at t
  simp [h] at t

theorem isotropic {f : K → F} (hf : AdditiveDegree 4 f)
    (h : ∀ i, vol (part f i)=9) :
    ∃ i : Row, ∀ k, direction k = i → 18 ≤ fee f k := by
  obtain ⟨u,a⟩ := escape h
  have c (p : Pair) : ∃ i, atDir p i = z :=
    (by decide : ∀ x y : F, ∃ i, atDir (x,y) i = z) _ _
  obtain ⟨i,b⟩ := c (bend f u u)
  have d : ∃ v, atDir (bend f v u) i ≠ z :=
    Classical.byContradiction (fun q => a i ((part_iff hf _ _).mpr fun v =>
      Classical.byContradiction (fun e => q ⟨v,e⟩)))
  obtain ⟨v,w⟩ := d
  refine ⟨i,?_⟩
  intro k ek
  subst i
  have x := (direction_zero k _).mpr b
  have y := fun t => w ((direction_zero k _).mp t)
  have r := mass_mono (plane (col_bend hf k v v) (col_bend hf k v u) (col_bend hf k u u))
  rw [mass_const,mass_board,x,(by decide : ∀ a b : F, b≠z → (det a b z).val=2) _ _ y] at r
  rw [fee,count_zero]
  omega

theorem line_core {f : K → F} (hf : AdditiveDegree 4 f) (h : vol (core f)=3) :
    ∃ b : Row → Nat, 45 ≤ four b ∧ (∀ i, b i ≤ 18) ∧ (∀ k, b (direction k) ≤ fee f k) := by
  rcases (pattern hf).2 h with w|w
  · refine ⟨cost f,w,?_,column_bound hf⟩
    intro i
    have e : vol (core f) ≤ vol (part f i) := vol_mono fun _ t => core_le hf t i
    rw [h] at e
    unfold cost tariff
    split
    · omega
    split
    · omega
    split <;> omega
  · obtain ⟨i,hi⟩ := isotropic hf w
    refine ⟨fun j => if j=i then 18 else 9,?_,?_,?_⟩
    · exact (by decide : ∀ i : Row, 45 ≤ four (fun j => if j=i then 18 else 9)) i
    · intro j
      dsimp only
      split <;> decide
    · intro k
      dsimp only
      split
      · exact hi k (by assumption)
      · have a := column_bound hf k
        rw [cost,w] at a
        exact a


theorem tally_add (b c : Key → Nat) :
    tally (fun k => b k + c k) = tally b + tally c := by
  dsimp only [tally,layer,four]
  omega

theorem tally_scale (n : Nat) (b : Key → Nat) :
    tally (fun k => n * b k) = n * tally b := by
  simp only [tally,layer,four,Nat.mul_add]

theorem tally_const (n : Nat) : tally (fun _ => n) = 16 * n := by
  dsimp only [tally,layer,four]
  omega

theorem tally_mass (w : K → Key → Nat) :
    mass (fun u => tally (w u)) = tally (fun k => mass fun u => w u k) := by
  simp only [tally,layer,four,mass_add]

def Period (f : K → F) (u : K) := ∀ k x, col f k (x+u) = col f k x
def Rigid (f : K → F) := ∀ u, Period f u → u=0

def bit (a : F) : Nat := if a=z then 0 else 1
def bits (p : Coeff) (k : Key) := bit (cell true p k.1 k.2.1 k.2.2)
def pulse (f : K → F) (u : K) (k : Key) := bit (diff u (col f k) 0)

theorem pulse_shape {f : K → F} (hf : AdditiveDegree 4 f) (u : K) :
    ∃ p, pulse f u = bits p := by
  obtain ⟨p,h⟩ := profile_fits (f := diff u f) (hf u)
  refine ⟨p,?_⟩
  funext k
  rw [pulse,col_diff,bits,col,h]

theorem min_weight (p : Coeff) :
    (6 ≤ tally (bits p) ∨ ∀ k, bits p k = 0) ∧
    (tally (bits p) = 6 → ∃ h : Bool, ∀ r s, bits p (h,r,s) = 0) :=
  (by decide +kernel : ∀ a b c d x y : F,
    let t := bits ((a,b),(c,d),(x,y))
    (6 ≤ tally t ∨ ∀ h r s, t (h,r,s)=0) ∧
    (tally t = 6 → ∃ h : Bool, ∀ r s, t (h,r,s) = 0)) p.1.1 p.1.2
    p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 |>.imp_left (fun d =>
      d.imp_right fun h k => h k.1 k.2.1 k.2.2)

theorem common {f : K → F} (hf : AdditiveDegree 4 f)
    {u : K} (h : core f u) (k : Key) : Radical (col f k) u := by
  rw [part_radical hf]
  exact core_le hf h _

theorem periodic {f : K → F} (hf : AdditiveDegree 4 f)
    {u : K} (h : core f u) (e : ∀ k, pulse f u k=0) : Period f u := by
  intro k x
  have t : diff u (col f k) 0 = z :=
    (by decide : ∀ a : F, bit a=0 → a=z) _ (e k)
  rw [translated (common hf h k),t]
  grind

theorem moving {f : K → F} (hf : AdditiveDegree 4 f)
    {u : K} (h : core f u) (k : Key) (e : pulse f u k ≠ 0) : fee f k = 27 := by
  have t : diff u (col f k) 0 ≠ z :=
    (by decide : ∀ a : F, bit a≠0 → a≠z) _ e
  exact radical_shift (common hf h k) t z

theorem weight {f : K → F} (hf : AdditiveDegree 4 f) (r : Rigid f)
    {u : K} (h : core f u) (ne : u≠0) : 6 ≤ tally (pulse f u) := by
  obtain ⟨p,e⟩ := pulse_shape hf u
  rw [e]
  exact (min_weight p).1.resolve_right fun q =>
    ne (r u (periodic hf h (e.symm ▸ q)))

theorem witness {P : K → Prop} (h : 1 < vol P) : ∃ u, P u ∧ u≠0 := by
  apply Classical.byContradiction
  intro t
  have e : vol P ≤ vol (fun u => u=0) :=
    vol_mono fun u p => Classical.byContradiction fun ne => t ⟨u,p,ne⟩
  rw [singleton] at e
  omega

theorem rigid_line {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (h : vol (core f)=3) : 234 ≤ missed f := by
  obtain ⟨b,lo,hi,bd⟩ := line_core hf h
  obtain ⟨u,v,ne⟩ := witness (show 1 < vol (core f) by omega)
  have e (k : Key) : b (direction k) + 9 * pulse f u k ≤ fee f k := by
    by_cases a : pulse f u k = 0
    · simpa [a] using bd k
    rw [moving hf v k a]
    have t := hi (direction k)
    have w : pulse f u k ≤ 1 := (by decide : ∀ a : F, bit a ≤ 1) _
    omega
  have s := tally_mono e
  rw [tally_add,tally_scale,tally_dir,total_fee] at s
  have w := weight hf r v ne
  omega

/-- In the absence of a nonzero response period, any strict improvement
on the explicit degree-four example must have a common radical of
dimension at least two. -/
theorem large_core {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) : 9 ≤ vol (core f) := by
  rcases dimensions (core_subspace hf) with h|h|h|h|h
  · have t := trivial_core hf h
    omega
  · have t := rigid_line hf r h
    omega
  all_goals omega


def active (f : K → F) (k : Key) : Prop := ∃ u, core f u ∧ pulse f u k ≠ 0

open Classical in
noncomputable def movingBit (f : K → F) (k : Key) := if active f k then 1 else 0

noncomputable def hit (f : K → F) (u : K) (k : Key) := flag (core f) u * pulse f u k

theorem moving_bound {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) :
    27 * movingBit f k ≤ fee f k := by
  by_cases e : active f k
  · obtain ⟨u,hu,ne⟩ := e
    rw [moving hf hu k ne]
    simp [movingBit,show active f k from ⟨u,hu,ne⟩]
  · simp [movingBit,e]

theorem moving_cost {f : K → F} (hf : AdditiveDegree 4 f) :
    27 * tally (movingBit f) ≤ missed f := by
  have e := tally_mono (moving_bound hf)
  rwa [tally_scale,total_fee] at e

theorem flag_shift {P : K → Prop} (h : Subspace P) {u : K} (p : P u) (x : K) :
    flag P (x+u) = flag P x := by
  have e : P (x+u) ↔ P x := by
    constructor
    · intro t
      simpa only [show x+u-u=x by grind] using h.sub t p
    · exact fun t => h.add t p
  by_cases t : P x
  · simp [flag,t,e.mpr t]
  · simp [flag,t,show ¬ P (x+u) from fun q => t (e.mp q)]

theorem slope_add {f : K → F} (hf : AdditiveDegree 4 f) (k : Key)
    {u : K} (h : core f u) (x : K) :
    diff (x+u) (col f k) 0 = diff x (col f k) 0 + diff u (col f k) 0 := by
  change col f k (0+(x+u))-col f k 0 = (col f k (0+x)-col f k 0) + _
  rw [show (0:K)+(x+u)=0+x+u by grind,translated (common hf h k)]
  grind

theorem hit_mass {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) :
    3 * mass (fun u => hit f u k) = 2 * vol (core f) * movingBit f k := by
  by_cases e : active f k
  · rw [movingBit,if_pos e,Nat.mul_one]
    obtain ⟨u,h,t⟩ := e
    have a := core_subspace hf
    have eq : ray u (fun v => hit f v k) = fun v => 2 * flag (core f) v := by
      funext v
      dsimp only [ray,hit,pulse]
      rw [flag_shift a h (v+u),flag_shift a h v,slope_add hf k h (v+u),slope_add hf k h v,
        ← Nat.mul_add,← Nat.mul_add,
        (by decide : ∀ x y : F, bit y≠0 → bit x + bit (x+y) + bit (x+y+y)=2) _ _ t,
        Nat.mul_comm]
    rw [← mass_ray u,eq,mass_scale]
    rfl
  · have eq : (fun u => hit f u k) = fun _ => 0 := by
      funext u
      by_cases p : core f u
      · have q : pulse f u k = 0 := Classical.byContradiction fun ne => e ⟨u,p,ne⟩
        simp [hit,q]
      · simp [hit,flag,p]
    rw [eq,mass_const,movingBit,if_neg e]
    simp

theorem active_count {f : K → F} (hf : AdditiveDegree 4 f) :
    3 * mass (fun u => tally (hit f u)) = 2 * vol (core f) * tally (movingBit f) := by
  rw [tally_mass,← tally_scale]
  simp only [hit_mass hf]
  exact tally_scale _ _

theorem each_weight {f : K → F} (hf : AdditiveDegree 4 f) (r : Rigid f) (u : K) :
    6 * flag (core f) u ≤ tally (hit f u) + 6 * flag (fun x => x=0) u := by
  by_cases a : core f u
  · by_cases b : u=0
    · simp [flag,b,(core_subspace hf).origin]
    · have t := weight hf r a b
      have e : hit f u = pulse f u := by
        funext k
        simp [hit,flag,a]
      simpa [e,flag,a,b] using t
  · simp [flag,a]

theorem packing {f : K → F} (hf : AdditiveDegree 4 f) (r : Rigid f) :
    18 * vol (core f) ≤ 2 * vol (core f) * tally (movingBit f) + 18 := by
  have a := mass_mono (each_weight hf r)
  rw [mass_scale,mass_add,mass_scale] at a
  change 6 * vol (core f) ≤ mass (fun u => tally (hit f u)) + 6 * vol (fun x => x=0) at a
  rw [singleton] at a
  have t := active_count hf
  omega

theorem only_plane {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) :
    vol (core f)=9 ∧ tally (movingBit f) = 8 ∧ 216 ≤ missed f := by
  have a := packing hf r
  have w := moving_cost hf
  have b : tally (movingBit f) ≤ 8 := by omega
  have c := Nat.mul_le_mul_left (2 * vol (core f)) b
  have e := large_core hf r small
  have h : vol (core f) = 9 := by omega
  rw [h] at a
  omega

/-- Any degree-at-most-four check with fewer than 216 misses has a
nonzero period of all sixteen translated responses, not necessarily
of the check itself. -/
theorem period_below {f : K → F} (hf : AdditiveDegree 4 f) (small : missed f < 216) :
    ∃ u : K, u ≠ 0 ∧ ∀ k x, col f k (x+u) = col f k x := by
  apply Classical.byContradiction
  intro bad
  have r : Rigid f := fun u t => Classical.byContradiction fun ne => bad ⟨u,ne,t⟩
  exact Nat.not_le_of_gt small (only_plane hf r (by omega)).2.2

end FormalResearch.Discrete.FiveIntersection
