import FormalResearch.Discrete.FiveNormalize
import FormalResearch.Discrete.FiveSignal

/-!
The finite screen for normalized checks over the 81-element field.
FiveSignal supplies the arithmetic certificate. Here every charge is
bounded by actual losses of four labelled columns, using their second
differences and the linear response on the common radical. No converse
or existence of representatives for the surviving codes is required.
-/
namespace FormalResearch.Discrete.FiveScreen
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuartic FiveNormalize

/-- Read one of the 24 quartic probes directly from a normalized code. -/
theorem lane {n : Nat} (hn : n < 1093) (s : Slot) :
    FiveSignal.read (FiveSignal.signal s) n = rebuild (unpack n) s := by
  have v0 : FiveSignal.read (FiveSignal.wave 729 0) n = digit (n/729) := by
    exact FiveSignal.wave_read 729 0 n (by decide) (by omega)
  have v1 : FiveSignal.read (FiveSignal.wave 243 1) n = digit (n/243) := by
    exact FiveSignal.wave_read 243 1 n (by decide) (by omega)
  have v2 : FiveSignal.read (FiveSignal.wave 81 2) n = digit (n/81) := by
    exact FiveSignal.wave_read 81 2 n (by decide) (by omega)
  have v3 : FiveSignal.read (FiveSignal.wave 27 3) n = digit (n/27) := by
    exact FiveSignal.wave_read 27 3 n (by decide) (by omega)
  have v4 : FiveSignal.read (FiveSignal.wave 9 4) n = digit (n/9) := by
    exact FiveSignal.wave_read 9 4 n (by decide) (by omega)
  have v5 : FiveSignal.read (FiveSignal.wave 3 5) n = digit (n/3) := by
    exact FiveSignal.wave_read 3 5 n (by decide) (by omega)
  have v6 : FiveSignal.read (FiveSignal.wave 1 6) n = digit n := by
    simpa only [Nat.div_one,digit] using FiveSignal.wave_read 1 6 n (by decide) (by omega)
  rcases (by decide : ∀ j : Slot,
    j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨
    j = ⟨4,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨6,by decide⟩ ∨ j = ⟨7,by decide⟩ ∨
    j = ⟨8,by decide⟩ ∨ j = ⟨9,by decide⟩ ∨ j = ⟨10,by decide⟩ ∨ j = ⟨11,by decide⟩ ∨
    j = ⟨12,by decide⟩ ∨ j = ⟨13,by decide⟩ ∨ j = ⟨14,by decide⟩ ∨ j = ⟨15,by decide⟩ ∨
    j = ⟨16,by decide⟩ ∨ j = ⟨17,by decide⟩ ∨ j = ⟨18,by decide⟩ ∨ j = ⟨19,by decide⟩ ∨
    j = ⟨20,by decide⟩ ∨ j = ⟨21,by decide⟩ ∨ j = ⟨22,by decide⟩ ∨ j = ⟨23,by decide⟩) s with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [FiveSignal.signal,rebuild,unpack,FiveSignal.plus_read,FiveSignal.turn_read,FiveSignal.nil_read,
      v0,v1,v2,v3,v4,v5,v6] <;> grind only

private def cm (a : F) (x : K) : K := if a=z then 0 else if a=o then x else x+x

def lift (x : FiveSignal.Vec) : K :=
  cm x.1 (basis r1) + cm x.2.1 (basis r2) + cm x.2.2 (basis r3)

private theorem lin {d : K → F} (add : ∀ u v, d (u+v)=d u+d v) (a : F) (x : K) :
    d (cm a x) = a*d x := by
  have t := add 0 0
  rw [show (0:K)+0=0 by grind] at t
  unfold cm
  split
  · grind
  split
  · grind
  rw [add]
  grind

theorem linear {d : K → F} (add : ∀ u v, d (u+v)=d u+d v) (x : FiveSignal.Vec) :
    d (lift x) = x.1 * d (basis r1) + x.2.1 * d (basis r2) + x.2.2 * d (basis r3) := by
  rw [lift,add,add,lin add,lin add,lin add]

theorem proj (h b : Bool) (v w : FiveSignal.Signal) (n : Nat) :
    FiveSignal.read (FiveSignal.projection h b v w) n =
      atDir (FiveSignal.read v n,FiveSignal.read w n) (group h b) := by
  cases h <;> cases b <;>
    simp only [FiveSignal.projection,if_true,if_false,Bool.false_eq_true,
      FiveSignal.plus_read,FiveSignal.sub_read]
  · exact (by decide : ∀ x y : F, x = atDir (x,y) (group false false)) _ _
  · exact (by decide : ∀ x y : F, y = atDir (x,y) (group false true)) _ _
  · exact (by decide : ∀ x y : F, x-y = atDir (x,y) (group true false)) _ _
  · exact (by decide : ∀ x y : F, x+y = atDir (x,y) (group true true)) _ _

def Models (f : K → F) (n : Nat) := ∀ s, FiveSignal.read (FiveSignal.signal s) n = probes f s

theorem represent {f : K → F} {n : Nat} (hn : n < 1093)
    (p : probes f = rebuild (unpack n)) : Models f n := by
  intro s
  rw [lane hn,p]

theorem coeff {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n)
    (h b : Bool) (j : Row) :
    FiveSignal.read (FiveSignal.linear (FiveSignal.coefficient j (FiveSignal.axis h b))) n =
      odd f h (basis j) (if b then r1 else r0) := by
  rw [FiveSignal.linear_read]
  unfold Models at a
  simp only [a]
  have d : FiveSignal.coefficient j (FiveSignal.axis h b) = FiveFlat.weights j (group h b) := by
    funext s
    have eq : FiveSignal.oddCode j (FiveSignal.axis h b) = FiveFlat.entryCode j (group h b) :=
      (by decide : ∀ j : Row, ∀ h b, FiveSignal.oddCode j (FiveSignal.axis h b) =
        FiveFlat.entryCode j (group h b)) j h b
    apply Fin.ext
    simp only [FiveSignal.coefficient,FiveFlat.weights,expand,eq]
  rw [d]
  change pair (FiveFlat.weights j (group h b)) (probes f) = _
  rw [← FiveFlat.recover hf,odd,col_diff,col_diff]
  cases h <;> cases b <;> rfl

theorem odd_read {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n)
    (h b : Bool) (x : FiveSignal.Vec) :
    FiveSignal.read (FiveSignal.oddSlope h b x) n = odd f h (lift x) (if b then r1 else r0) := by
  simp only [FiveSignal.oddSlope,FiveSignal.along_read,coeff hf a]
  exact (linear (d := fun u => odd f h u (if b then r1 else r0))
    (fun u v => odd_add hf h u v _) x).symm

theorem form_read {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n)
    (h b : Bool) (x y : FiveSignal.Vec) :
    FiveSignal.read (FiveSignal.bendAt h b x y) n = form f (group h b) (lift x) (lift y) := by
  let i := group h b
  have rhs (u : K) : form f i u (lift y) =
      y.1 * form f i u (basis r1) + y.2.1 * form f i u (basis r2) +
      y.2.2 * form f i u (basis r3) := by
    apply linear (d := form f i u) _ y
    intro v w
    rw [form_swap,form_add hf,form_swap f i v,form_swap f i w]
  have lhs := linear (d := fun u => form f i u (lift y))
    (fun u v => form_add hf i u v (lift y)) x
  change _ = form f i (lift x) (lift y)
  rw [lhs,rhs,rhs,rhs,form_swap f i (basis r2) (basis r1),
    form_swap f i (basis r3) (basis r1),form_swap f i (basis r3) (basis r2)]
  unfold Models at a
  simp only [FiveSignal.bendAt,FiveSignal.along_read,proj,a]
  rfl

theorem minor_read {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n)
    (h b : Bool) (p : FiveSignal.Vec × FiveSignal.Vec) :
    FiveSignal.read (FiveSignal.minor h b p) n =
      det (form f (group h b) (lift p.1) (lift p.1))
        (form f (group h b) (lift p.1) (lift p.2))
        (form f (group h b) (lift p.2) (lift p.2)) := by
  simp only [FiveSignal.minor,FiveSignal.sub_read,FiveSignal.times_read,form_read hf a,det]

theorem period_core {f : K → F} (p : Period f (basis r0)) :
    core f (basis r0) := by
  have a (k : Key) : diff (basis r0) (col f k) = fun _ => z := by
    funext u
    rw [diff,p]
    grind
  intro u
  have e (j : Row) : col (diff u (diff (basis r0) f)) (false,j,false) 0 = z := by
    rw [← col_diff,← col_diff,a,diff]
    decide
  exact Prod.ext (e r0) (e r1)

theorem radical_of_three {f : K → F} (hf : AdditiveDegree 4 f)
    (p : Period f (basis r0)) {i : Row} {x : K}
    (a : form f i x (basis r1)=z) (b : form f i x (basis r2)=z)
    (c : form f i x (basis r3)=z) : part f i x := by
  rw [member hf]
  have t : form f i x (basis r0) = z :=
    (part_iff hf _ _).mp (core_le hf (period_core p) i) x
  intro y
  have e : cm y.vec.1 (basis r0) + lift (y.vec.2) = y :=
    (by decide : ∀ a b c d : F, cm a (basis r0) + lift (b,c,d) = ⟨(a,b,c,d)⟩)
      y.vec.1 y.vec.2.1 y.vec.2.2.1 y.vec.2.2.2
  have add (u v : K) : form f i x (u+v) = form f i x u + form f i x v := by
    rw [form_swap,form_add hf,form_swap f i u,form_swap f i v]
  rw [← e,add,lin add,linear add,a,b,c,t]
  grind

theorem motion_read {f : K → F} (hf : AdditiveDegree 4 f) (p : Period f (basis r0))
    {n : Nat} (a : Models f n) {h b : Bool} (t : (FiveSignal.move h b).testBit n = true) :
    ∃ x, part f (group h b) x ∧ (odd f h x r0 ≠ z ∨ odd f h x r1 ≠ z) := by
  rw [FiveSignal.move,FiveSignal.union_map] at t
  obtain ⟨u,_,e⟩ := t
  simp only [FiveSignal.motion,FiveSignal.cut_bit,Nat.testBit_or,FiveSignal.unit_read,
    form_read hf a,odd_read hf a,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_false_iff,
    decide_eq_false_iff_not,Decidable.not_not,Bool.false_eq_true,if_false,if_true] at e
  refine ⟨lift u,?_,e.1⟩
  exact radical_of_three hf p e.2.1.1 e.2.1.2 e.2.2

/-- Four response columns belonging to one of the four projective directions. -/
def key (h b t s : Bool) : Key := (h,group t b,s)

theorem key_dir (h b t s : Bool) : direction (key h b t s) = group h b := by
  cases h <;> cases b <;> cases t <;> cases s <;> rfl

theorem sign_form (f : K → F) (u v : K) (h b t s : Bool) :
    even (bend f u v) h (group t b) s =
      if t then -form f (group h b) u v else form f (group h b) u v :=
  (by decide : ∀ x y : F, ∀ h b t s : Bool, even (x,y) h (group t b) s =
    if t then -atDir (x,y) (group h b) else atDir (x,y) (group h b))
    (bend f u v).1 (bend f u v).2 h b t s

/-- Translate the number of zeros forced on each affine plane into a
bound for one column by averaging over all translates. -/
theorem minor_fee {f : K → F} (hf : AdditiveDegree 4 f)
    (h b t s : Bool) (u v : K) :
    9 * (det (form f (group h b) u u) (form f (group h b) u v)
      (form f (group h b) v v)).val ≤ fee f (key h b t s) := by
  let k := key h b t s
  have e := mass_mono (plane (col_bend hf k u u) (col_bend hf k u v)
    (col_bend hf k v v))
  rw [mass_const,mass_board] at e
  rw [fee,count_zero]
  dsimp only [k,key] at e ⊢
  have minus (x y w : F) : det (-x) (-y) (-w) = det x y w :=
    (by decide : ∀ a b c : F, det (-a) (-b) (-c) = det a b c) _ _ _
  cases t <;>
    simp only [sign_form,if_true,if_false,Bool.false_eq_true,minus] at e <;> omega

def heightAt (n : Nat) (h b : Bool) :=
  FiveSignal.height ((FiveSignal.major h b).testBit n) ((FiveSignal.splitMinor h b).testBit n)

theorem height_le (n : Nat) (h b : Bool) : heightAt n h b ≤ 2 :=
  (by decide : ∀ a b, FiveSignal.height a b ≤ 2) _ _

theorem floor_fee {f : K → F} (hf : AdditiveDegree 4 f)
    {n : Nat} (a : Models f n) (h b t s : Bool) :
    9 * heightAt n h b ≤ fee f (key h b t s) := by
  have low (p : FiveSignal.Vec × FiveSignal.Vec) :
      9 * (FiveSignal.read (FiveSignal.minor h b p) n).val ≤ fee f (key h b t s) := by
    rw [minor_read hf a]
    exact minor_fee hf h b t s _ _
  unfold heightAt FiveSignal.height
  split
  · rename_i e
    rw [FiveSignal.splitMinor,FiveSignal.union_map] at e
    obtain ⟨p,_,q⟩ := e
    rw [FiveSignal.minus_read,decide_eq_true_eq] at q
    have c := low p
    rw [q] at c
    exact c
  split
  · rename_i e
    rw [FiveSignal.major,FiveSignal.union_map] at e
    obtain ⟨p,_,q⟩ := e
    rw [FiveSignal.unit_read,decide_eq_true_eq] at q
    have c := low p
    have d := (by decide : ∀ x : F, x ≠ 0 → 1 ≤ x.val) _ q
    omega
  exact Nat.zero_le _

def block (g : Key → Nat) (h b : Bool) :=
  g (key h b false false) + g (key h b false true) +
    (g (key h b true false) + g (key h b true true))

/-- A nonzero odd coordinate forces at least two moving columns in
each of the two four-column groups on that axis. -/
theorem move_weight {f : K → F} (hf : AdditiveDegree 4 f)
    {h : Bool} {u : K} (nz : odd f h u r0 ≠ z ∨ odd f h u r1 ≠ z) (b : Bool) :
    2 ≤ block (pulse f u) h b := by
  obtain ⟨p,e⟩ := profile_fits (f := diff u f) (hf u)
  have cmv (i : Row) (s : Bool) : diff u (col f (h,i,s)) 0 = cell true p h i s := by
    rw [col_diff]
    exact e _ _ _
  simp only [odd,cmv] at nz
  simp only [block,pulse,key,cmv]
  exact (by decide +kernel : ∀ x y a c : F, ∀ b : Bool,
    let g := fun r s => evenRow (x,y) r + signedTerm true s (oddRow (a,c) r)
    g r0 true - g r0 false ≠ z ∨ g r1 true - g r1 false ≠ z →
    2 ≤ bit (g (group false b) false) + bit (g (group false b) true) +
      (bit (g (group true b) false) + bit (g (group true b) true)))
      (evenPart p.1 h).1 (evenPart p.1 h).2
      (if h then p.2.2 else p.2.1).1 (if h then p.2.2 else p.2.1).2 b nz

/-- Every moving column is balanced, so two columns cost 27 each in
place of their basic minor lower bounds. -/
theorem motion_fee {f : K → F} (hf : AdditiveDegree 4 f)
    {h b : Bool} {u : K} (r : part f (group h b) u)
    (nz : odd f h u r0 ≠ z ∨ odd f h u r1 ≠ z)
    {d : Nat} (hd : d ≤ 2) (lo : ∀ t s, 9*d ≤ fee f (key h b t s)) :
    18 * (3+d) ≤ block (fee f) h b := by
  have a (t s : Bool) :
      9*d + (27 - 9*d) * pulse f u (key h b t s) ≤ fee f (key h b t s) := by
    by_cases q : diff u (col f (key h b t s)) 0 = z
    · simp only [pulse,bit,q,if_true,Nat.mul_zero,Nat.add_zero]
      exact lo _ _
    have a : Radical (col f (key h b t s)) u := by rw [part_radical hf,key_dir]; exact r
    have eq : fee f (key h b t s) = 27 := radical_shift a q z
    simp only [pulse,bit,if_neg q,Nat.mul_one,eq]
    omega
  have w := Nat.mul_le_mul_left (27 - 9*d) (move_weight hf nz b)
  have e₀ := a false false
  have e₁ := a false true
  have e₂ := a true false
  have e₃ := a true true
  simp only [block,Nat.mul_add,Nat.mul_two] at w
  unfold block
  omega

theorem group_bound {f : K → F} (hf : AdditiveDegree 4 f)
    (p : Period f (basis r0)) {n : Nat} (a : Models f n) (h b : Bool) :
    18 * FiveSignal.amount n h b ≤ block (fee f) h b := by
  have lo := floor_fee hf a h b
  unfold FiveSignal.amount FiveSignal.rate
  split
  · rename_i t
    obtain ⟨u,r,nz⟩ := motion_read hf p a t
    exact motion_fee hf r nz (height_le n h b) lo
  change 18 * (2 * heightAt n h b) ≤ _
  have e₀ := lo false false
  have e₁ := lo false true
  have e₂ := lo true false
  have e₃ := lo true true
  unfold block
  omega

/-- The four blocks partition the sixteen labels, with no overlap. -/
theorem packing_bound {f : K → F} (hf : AdditiveDegree 4 f)
    (p : Period f (basis r0)) {n : Nat} (a : Models f n) :
    18 * (FiveSignal.amount n false false + FiveSignal.amount n false true +
      (FiveSignal.amount n true false + FiveSignal.amount n true true)) ≤ missed f := by
  have r (g : Key → Nat) (h : Bool) : block g h false + block g h true = layer g h := by
    change g (h,r0,false) + g (h,r0,true) + (g (h,r2,false) + g (h,r2,true)) +
      (g (h,r1,false) + g (h,r1,true) + (g (h,r3,false) + g (h,r3,true))) =
      g (h,r0,false) + g (h,r0,true) + (g (h,r1,false) + g (h,r1,true)) +
      (g (h,r2,false) + g (h,r2,true)) + (g (h,r3,false) + g (h,r3,true))
    omega
  have lower (h : Bool) : 18 * (FiveSignal.amount n h false + FiveSignal.amount n h true) ≤
      layer (fee f) h := by
    rw [← r,Nat.mul_add]
    exact Nat.add_le_add (group_bound hf p a h false) (group_bound hf p a h true)
  rw [← total_fee,tally,Nat.mul_add]
  exact Nat.add_le_add (lower false) (lower true)

/-- Every strict counterexample to the proposed degree-four optimum
has an equally good representative with a prescribed response period
and one of the 25 listed leading codes. The lower terms remain free. -/
theorem twenty_five {f : K → F} (hf : AdditiveDegree 4 f)
    (nf : ¬ AdditiveDegree 3 f) (small : missed f < 234) :
    ∃ (g : K → F) (i : Fin 1093), AdditiveDegree 4 g ∧ ¬ AdditiveDegree 3 g ∧
      missed g = missed f ∧ Period g (basis r0) ∧ probes g = rebuild (unpack i.val) ∧
      i.val ∈ FiveSignal.exceptional := by
  obtain ⟨g,i,d,e,t,p,y⟩ := counterexample hf nf small
  refine ⟨g,i,d,e,t,p,y,(FiveSignal.filter_iff i.isLt).mp ?_⟩
  have w := packing_bound d p (represent i.isLt y)
  omega

theorem exact_list : FiveSignal.exceptional.length = 25 ∧ FiveSignal.exceptional.Nodup ∧
    ∀ i ∈ FiveSignal.exceptional, i < 1093 := by decide

end FormalResearch.Discrete.FiveScreen
