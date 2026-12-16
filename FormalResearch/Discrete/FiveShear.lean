import FormalResearch.Discrete.FiveTangent

/-!
A normalized common radical vector eliminates eight Hessian probes.
Vanishing of both odd slopes on one axis eliminates eight more
linear coordinates. The remaining three trits permit two explicit
plane tests on each axis. The interpolation matrix and the plane
tests are checked on the corresponding finite domains.
-/
namespace FormalResearch.Discrete.FiveShear
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuarticSpan FiveQuartic
open FiveScreen FiveTangent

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

def left (s : Slot) : Row := ⟨(s.val / 2)%4,Nat.mod_lt _ (by decide)⟩
def right (s : Slot) : Bool := decide (s.val%2 = 1)

def tail (a b c : F) (s : Slot) :=
  if s.val=16 then a else if s.val=17 then b else if s.val=18 then c else z

def pick (h : Bool) (v : Slot → F) :=
  if h then tail (v 19) (v 20) (v 21) else tail (v 17) (v 18) (v 19)

def inputs (h : Bool) (v : Slot → F) (s : Slot) :=
  if s.val < 8 then v s else if s.val < 16 then
    pair (FiveFlat.weights (left s) (group h (right s))) v
  else pick h v s

def inverseRow (h : Bool) (s : Slot) : Slot → F :=
  expand <| match (if h then 24 else 0)+s.val with
    | 0 => 1
    | 1 => 3
    | 2 => 9
    | 3 => 27
    | 4 => 81
    | 5 => 243
    | 6 => 729
    | 7 => 2187
    | 8 => 151175595
    | 9 => 398729324
    | 10 => 388294250
    | 11 => 77497574
    | 12 => 253102813
    | 13 => 1160874728
    | 14 => 815030701
    | 15 => 137844283
    | 16 => 418930336
    | 17 => 43046721
    | 18 => 129140163
    | 19 => 387420489
    | 20 => 6561
    | 21 => 19683
    | 22 => 23109565
    | 23 => 8604993
    | 24 => 1
    | 25 => 3
    | 26 => 9
    | 27 => 27
    | 28 => 81
    | 29 => 243
    | 30 => 729
    | 31 => 2187
    | 32 => 881254010
    | 33 => 52708745
    | 34 => 55664672
    | 35 => 990856704
    | 36 => 294877598
    | 37 => 1099330994
    | 38 => 89410345
    | 39 => 863231634
    | 40 => 84017530
    | 41 => 1014660973
    | 42 => 862206839
    | 43 => 43046721
    | 44 => 129140163
    | 45 => 387420489
    | 46 => 6561
    | _ => 19683

def reconstruct (h : Bool) (v : Slot → F) (s : Slot) := pair (inverseRow h s) v

private theorem inputs_add (h : Bool) (v w : Slot → F) :
    inputs h (fun s => v s + w s) = fun s => inputs h v s + inputs h w s := by
  funext s
  unfold inputs
  split
  · rfl
  split
  · exact pair_add _ _ _
  cases h <;> simp only [pick,tail,Bool.false_eq_true,if_true,if_false] <;>
    split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> rfl

private theorem inputs_mul (h : Bool) (a : F) (v : Slot → F) :
    inputs h (fun s => a*v s) = fun s => a * inputs h v s := by
  funext s
  unfold inputs
  split
  · rfl
  split
  · exact pair_mul _ _ _
  cases h <;> simp only [pick,tail,Bool.false_eq_true,if_true,if_false] <;>
    split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> grind

private theorem inputs_zero (h : Bool) : inputs h (fun _ => z) = fun _ => z := by
  funext s
  unfold inputs
  split
  · rfl
  split
  · exact pair_zero _
  simp [pick,tail]

/-- One bit per basis monomial; both coefficient arrays are checked. -/
private def packedColumn (s : Slot) : FiveSignal.Signal :=
  match s.val with
  | 0 => (59,0)
  | 1 => (45,0)
  | 2 => (64,1793)
  | 3 => (134,1280)
  | 4 => (2306,4160)
  | 5 => (16,4680)
  | 6 => (4100,2688)
  | 7 => (1040,2208)
  | 8 => (57345,0)
  | 9 => (41153,0)
  | 10 => (65600,139266)
  | 11 => (16640,131586)
  | 12 => (147584,65540)
  | 13 => (1024,98820)
  | 14 => (270600,0)
  | 15 => (337928,0)
  | 16 => (65536,279056)
  | 17 => (137216,16400)
  | 18 => (427040,0)
  | 19 => (299040,0)
  | 20 => (4352,2113)
  | 21 => (1056,136)
  | 22 => (1665,6506)
  | _ => (1155,7036)

private theorem read_column : ∀ i : Top, ∀ s : Slot,
    FiveSignal.read (packedColumn s) i.val = column i s := by decide +kernel

private def dot (v : Slot → F) (p : Slot → FiveSignal.Signal) :=
  ((List.finRange 24).map (fun s => FiveSignal.scale (v s) (p s))).foldr FiveSignal.plus FiveSignal.nil

private theorem read_dot (v : Slot → F) (p : Slot → FiveSignal.Signal) (i : Top) :
    FiveSignal.read (dot v p) i.val = pair v (fun s => FiveSignal.read (p s) i.val) := by
  unfold dot pair
  induction List.finRange 24 with
  | nil => exact FiveSignal.nil_read _
  | cons a l ih =>
    simp only [List.map_cons,List.foldr_cons,FiveSignal.plus_read,FiveSignal.scale_read,List.sum_cons,ih]

private def triple (a b c : FiveSignal.Signal) (s : Slot) :=
  if s.val=16 then a else if s.val=17 then b else if s.val=18 then c else FiveSignal.nil

private def packed (h : Bool) (s : Slot) :=
  if s.val < 8 then packedColumn s else if s.val < 16 then
    dot (FiveFlat.weights (left s) (group h (right s))) packedColumn
  else if h then triple (packedColumn 19) (packedColumn 20) (packedColumn 21) s
  else triple (packedColumn 17) (packedColumn 18) (packedColumn 19) s

private theorem read_packed (i : Top) (h : Bool) (s : Slot) :
    FiveSignal.read (packed h s) i.val = inputs h (column i) s := by
  unfold packed inputs
  split
  · exact read_column i _
  split
  · simp only [read_dot,read_column]
  cases h <;>
    simp only [pick,triple,tail,Bool.false_eq_true,if_false,if_true,apply_ite
      (fun y => FiveSignal.read y i.val),read_column,FiveSignal.nil_read] <;> rfl

private theorem matrix : ∀ h : Bool, ∀ s : Slot,
    packedColumn s = dot (inverseRow h s) (packed h) := by decide +kernel

private theorem basis_entries (h : Bool) (i : Top) (s : Slot) :
    column i s = reconstruct h (inputs h (column i)) s := by
  rw [← read_column i s,matrix h,read_dot]
  simp only [read_packed]
  rfl

theorem inverse_ok {f : K → F} (hf : AdditiveDegree 4 f) (h : Bool) :
    probes f = reconstruct h (inputs h (probes f)) := by
  apply quartic_induction (fun g => probes g = reconstruct h (inputs h (probes g))) _ _ _ _ hf
  · intro g hg
    rw [probes_cubic hg,inputs_zero]
    funext s
    rw [reconstruct,pair_zero]
  · intro i
    rw [columns]
    exact funext (basis_entries h i)
  · intro g u a b
    rw [probes_add,inputs_add]
    funext s
    rw [reconstruct,pair_add]
    rw [congrFun a s,congrFun b s]
    rfl
  · intro x g a
    rw [probes_mul,inputs_mul]
    funext s
    rw [reconstruct,pair_mul]
    exact congrArg (x * ·) (congrFun a s)

private theorem first8 {f : K → F} (u : core f (basis r0))
    (s : Slot) (p : s.val < 8) : probes f s = z := by
  have e (i : Row) : bend f (basis r0) (basis i) = nilPair := by
    rw [bend_swap]
    exact u _
  rcases (by decide : ∀ j : Slot, j.val < 8 →
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) s p with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg Prod.fst (e r0)
  · exact congrArg Prod.snd (e r0)
  · exact congrArg Prod.fst (e r1)
  · exact congrArg Prod.snd (e r1)
  · exact congrArg Prod.fst (e r2)
  · exact congrArg Prod.snd (e r2)
  · exact congrArg Prod.fst (e r3)
  · exact congrArg Prod.snd (e r3)

theorem trits {f : K → F} (hf : AdditiveDegree 4 f) (u : core f (basis r0))
    {h : Bool} (q : Quiet f h) :
    ∃ a b c : F, probes f = reconstruct h (tail a b c) := by
  have odd_zero (i : Row) (b : Bool) :
      pair (FiveFlat.weights i (group h b)) (probes f) = z := by
    rw [← FiveFlat.recover hf]
    have v : odd f h (basis i) (if b then r1 else r0) = z := by
      cases b
      · exact (q _).1
      · exact (q _).2
    rw [odd,col_diff,col_diff] at v
    cases h <;> cases b <;> exact v
  have eq : inputs h (probes f) = pick h (probes f) := by
    funext s
    have zero (p : s.val<16) : pick h (probes f) s = z := by
      cases h <;> simp [pick,tail,show s.val≠16 by omega,show s.val≠17 by omega,
        show s.val≠18 by omega]
    unfold inputs
    split
    · rename_i e
      rw [first8 u s e,zero (by omega)]
    split
    · rw [odd_zero,zero (by assumption)]
    rfl
  have t := inverse_ok hf h
  rw [eq,pick] at t
  split at t <;> exact ⟨_,_,_,t⟩

theorem zero_class {f : K → F} (hf : AdditiveDegree 4 f)
    (p : probes f = fun _ => z) : AdditiveDegree 3 f := by
  have e : residue f = f := by
    have d : extract f = fun _ => z := by
      funext i
      rw [extract,p,pair_zero]
    funext x
    rw [residue,restore,d,pair_zero]
    grind
  rw [← e]
  exact residual_cubic hf

private def lin (x : FiveSignal.Vec) (a b c : F) := x.1*a + x.2.1*b + x.2.2*c

def mat (v : Slot → F) (i : Row) (x y : FiveSignal.Vec) :=
  let a := atDir (v 8,v 9) i
  let c := atDir (v 10,v 11) i
  let d := atDir (v 12,v 13) i
  let e := atDir (v 14,v 15) i
  let f := atDir (v 16,v 17) i
  let g := atDir (v 18,v 19) i
  lin x (lin y a c d) (lin y c e f) (lin y d f g)

theorem mat_formula {f : K → F} (hf : AdditiveDegree 4 f) (i : Row) (x y : FiveSignal.Vec) :
    mat (probes f) i x y = form f i (lift x) (lift y) := by
  have rhs (u : K) : form f i u (lift y) =
      y.1 * form f i u (basis r1) + y.2.1 * form f i u (basis r2) +
      y.2.2 * form f i u (basis r3) := by
    apply linear (d := form f i u) _ y
    intro v w
    rw [form_swap,form_add hf,form_swap f i v,form_swap f i w]
  have lhs := linear (d := fun u => form f i u (lift y))
    (fun u v => form_add hf i u v (lift y)) x
  rw [lhs,rhs,rhs,rhs,form_swap f i (basis r2) (basis r1),
    form_swap f i (basis r3) (basis r1),form_swap f i (basis r3) (basis r2)]
  rfl

def planes (h k : Bool) : FiveSignal.Vec × FiveSignal.Vec :=
  if h then
    if k then ((0,1,1),(1,0,2)) else ((0,1,0),(1,0,1))
  else
    if k then ((0,0,1),(1,0,0)) else ((0,1,1),(1,0,1))

def tariffAt (v : Slot → F) (h k j : Bool) :=
  let p := planes h k
  let m := mat v (group h j)
  (det (m p.1 p.1) (m p.1 p.2) (m p.2 p.2)).val

def price (v : Slot → F) (h k : Bool) :=
  tariffAt v h k false + tariffAt v h k true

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

private def unit (j s : Slot) := if s=j then o else z

private def sparse (h : Bool) (a b c : F) (s : Slot) : F :=
  a * inverseRow h s 16 + b * inverseRow h s 17 + c * inverseRow h s 18

private theorem tail_sum (a b c : F) : tail a b c =
    fun s => a * unit 16 s + b * unit 17 s + c * unit 18 s := by
  funext s
  exact (by decide +kernel : ∀ a b c : F, ∀ s : Slot,
    tail a b c s = a * unit 16 s + b * unit 17 s + c * unit 18 s) _ _ _ _

private theorem three_terms (h : Bool) (a b c : F) :
    reconstruct h (tail a b c) = sparse h a b c := by
  funext s
  rw [reconstruct,tail_sum,pair_add,pair_add,pair_mul,pair_mul,pair_mul]
  unfold unit
  rw [pair_unit,pair_unit,pair_unit]
  rfl

private theorem tested : ∀ h : Bool, ∀ a b c : F,
    a=z ∧ b=z ∧ c=z ∨ ∃ k, 2 ≤ price (sparse h a b c) h k := by decide +kernel

theorem two_planes : ∀ h : Bool, ∀ a b c : F,
    let v := reconstruct h (tail a b c)
    a=z ∧ b=z ∧ c=z ∨ ∃ k, 2 ≤ price v h k := by
  intro h a b c
  dsimp only
  rw [three_terms]
  exact tested h a b c

theorem floor {f : K → F} (hf : AdditiveDegree 4 f) (h k : Bool) :
    36 * price (probes f) h k ≤ layer (fee f) h := by
  have e (j t s : Bool) :
      9 * tariffAt (probes f) h k j ≤ fee f (key h j t s) := by
    simp only [tariffAt,mat_formula hf]
    exact minor_fee hf _ _ _ _ _ _
  have q (j : Bool) : 36 * tariffAt (probes f) h k j ≤ FiveScreen.block (fee f) h j := by
    have a := e j false false
    have b := e j false true
    have c := e j true false
    have d := e j true true
    unfold FiveScreen.block
    omega
  rw [price,Nat.mul_add,← partition]
  exact Nat.add_le_add (q false) (q true)

theorem separated {f : K → F} (hf : AdditiveDegree 4 f) (nf : ¬ AdditiveDegree 3 f)
    (u : core f (basis r0)) {h : Bool} (q : Quiet f h) : 72 ≤ layer (fee f) h := by
  obtain ⟨a,b,c,e⟩ := trits hf u q
  rcases two_planes h a b c with ⟨rfl,rfl,rfl⟩|⟨k,t⟩
  · have zero : tail z z z = fun _ => z := by funext s; simp [tail]
    have dead : probes f = fun _ => z := by
      rw [e,zero]
      funext s
      rw [reconstruct,pair_zero]
    exact False.elim (nf (zero_class hf dead))
  · rw [← e] at t
    have bnd := floor hf h k
    omega

/-- Equality with the sharp lower bound forces a common nonzero
translation period of the response columns. No period of f is asserted. -/
theorem period_at_threshold {f : K → F} (hf : AdditiveDegree 4 f)
    (nf : ¬ AdditiveDegree 3 f) (small : missed f ≤ 234) :
    ∃ u : K, u≠0 ∧ ∀ k x, col f k (x+u) = col f k x := by
  apply Classical.byContradiction
  intro bad
  have r : Rigid f := fun u t => Classical.byContradiction fun ne => bad ⟨u,ne,t⟩
  obtain ⟨g,h,d,n,_,_,c,e,q⟩ := chart_reduction hf nf r small
  have w := separated d n c q
  omega

/-- Nontrivial common radical already forces divisibility by nine,
without any restriction on the lower terms of the check. -/
theorem common_mod {f : K → F} (hf : AdditiveDegree 4 f)
    {u : K} (ne : u≠0) (p : core f u) : missed f % 9 = 0 := by
  have e (k : Key) : fee f k % 9 = 0 % 9 :=
    singular_mod (quadratic hf k) ⟨u,ne,common hf p k⟩
  rw [← total_fee,tally_mod (g := fun _ => 0) e,tally_const]

theorem below240 {f : K → F} (hf : AdditiveDegree 4 f) (small : missed f < 240) :
    missed f ≤ 234 ∧ missed f % 9 = 0 ∧
      ∃ u : K, u≠0 ∧ ∀ k x, col f k (x+u) = col f k x := by
  have k := dimensions (core_subspace hf)
  have n : vol (core f) ≠ 1 := fun v => Nat.not_le_of_gt small (trivial_core hf v)
  obtain ⟨u,p,ne⟩ := witness (show 1 < vol (core f) by omega)
  have t := common_mod hf ne p
  refine ⟨by omega,t,?_⟩
  by_cases d : AdditiveDegree 3 f
  · have a := (gap d (by omega)).1
    exact FivePencil.period_below hf (by omega)
  exact period_at_threshold hf d (by omega)

end FormalResearch.Discrete.FiveShear
