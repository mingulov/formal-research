import FormalResearch.Discrete.FiveScreen
import FormalResearch.Discrete.FiveLedger

/-!
A sharp minimum for genuine quartics. The first-coordinate period
belongs to the sixteen columns, not necessarily to the function.
Every admitted response is represented on the three-dimensional
quotient by one of the arithmetic families checked by FiveLedger.
-/
namespace FormalResearch.Discrete.FiveExact
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuarticSpan FiveQuartic
open FiveNormalize FiveScreen

private theorem prof_add (f g : K → F) (a : Bool) (r : Row) (s : Bool) :
    profile (fun x => f x + g x) 0 a r s =
    profile f 0 a r s + profile g 0 a r s := by
  simp only [at_label,checkSum]
  grind

private theorem prof_mul (t : F) (f : K → F) (a : Bool) (r : Row) (s : Bool) :
    profile (fun x => t * f x) 0 a r s = t * profile f 0 a r s := by
  simp only [at_label,checkSum]
  grind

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


/-- Eight interpolation rows, verified on all nineteen basis quartics
and both signs of each label. -/
theorem centres : ∀ i : Top, ∀ h j t s : Bool,
    profile (basic i) 0 h (group t j) s = pair (FiveLedger.centre h j t) (column i) :=
  by decide +kernel

theorem origin {f : K → F} (hf : AdditiveDegree 4 f) (h j t s : Bool) :
    profile (restore f) 0 h (group t j) s = pair (FiveLedger.centre h j t) (probes f) := by
  apply quartic_induction (fun g =>
    profile (restore g) 0 h (group t j) s = pair (FiveLedger.centre h j t) (probes g))
    _ _ _ _ hf
  · intro g hg
    have e : restore g = fun _ => z := by
      funext x
      unfold restore
      have eq : extract g = fun _ => z := by
        funext i
        rw [extract,probes_cubic hg,pair_zero]
      rw [eq,pair_zero]
    rw [e,probes_cubic hg,pair_zero]
    rfl
  · intro i
    rw [restored,columns]
    exact centres i h j t s
  · intro g w a b
    have e : restore (fun x => g x + w x) = fun x => restore g x + restore w x := by
      have y : extract (fun x => g x + w x) = fun i => extract g i + extract w i := by
        funext i
        rw [extract,probes_add,pair_add]
        rfl
      funext x
      rw [restore,y,pair_add]
      rfl
    rw [e,prof_add,a,b,probes_add,pair_add]
  · intro c g a
    have e : restore (fun x => c*g x) = fun x => c * restore g x := by
      have y : extract (fun x => c*g x) = fun i => c * extract g i := by
        funext i
        rw [extract,probes_mul,pair_mul]
        rfl
      funext x
      rw [restore,y,pair_mul]
      rfl
    rw [e,prof_mul,a,probes_mul,pair_mul]

def tailPair (p : Coeff) (h : Bool) : Pair := if h then p.2.2 else p.2.1

theorem cell_exact (p : Coeff) (h j t s : Bool) :
    cell true p h (group t j) s =
      FiveLedger.constant p.1.1 p.1.2 (tailPair p h).1 (tailPair p h).2 h j t s :=
  (by decide +kernel : ∀ a b x y : F, ∀ h j t s : Bool,
    evenRow (evenPart (a,b) h) (group t j) +
      signedTerm true s (oddRow (x,y) (group t j)) = FiveLedger.constant a b x y h j t s)
    p.1.1 p.1.2 (tailPair p h).1 (tailPair p h).2 h j t s

theorem at_origin {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n) :
    ∃ p : Coeff, ∀ h j t s, col f (key h j t s) 0 =
      FiveSignal.read (FiveSignal.linear (FiveLedger.centre h j t)) n +
      FiveLedger.constant p.1.1 p.1.2 (tailPair p h).1 (tailPair p h).2 h j t s := by
  obtain ⟨p,e⟩ := profile_fits (residual_cubic hf)
  refine ⟨p,?_⟩
  intro h j t s
  have w := e h (group t j) s
  unfold residue at w
  rw [prof_add,prof_mul,origin hf,cell_exact] at w
  unfold Models at a
  simp only [FiveSignal.linear_read,a]
  exact (by decide : ∀ v x y : F, v + m*x = y → v = x+y) _ _ _ w

/-- Even part of the first difference, read off the first two rows. -/
def central (f : K → F) (j : Bool) (w : K) :=
  -(diff w (col f (key false j false false)) 0 +
    diff w (col f (key false j false true)) 0)

/-- Removing the quadratic diagonal in characteristic three leaves a linear functional. -/
def gradient (f : K → F) (j : Bool) (w : K) :=
  central f j w + form f (group false j) w w

theorem additive {f : K → F} (hf : AdditiveDegree 4 f) (j : Bool) (u v : K) :
    gradient f j (u+v) = gradient f j u + gradient f j v := by
  have add (s : Bool) :
      let g := col f (key false j false s)
      diff (u+v) g 0 = diff u g 0 + diff v g 0 + form f (group false j) u v := by
    have d := col_bend hf (key false j false s) u v 0
    have e : even (bend f u v) false (group false j) s = form f (group false j) u v :=
      sign_form f u v false j false s
    have a (x : K) : 0+x=x := by grind
    dsimp only [key] at d ⊢
    rw [e] at d
    simp only [diff,a] at d ⊢
    grind
  rw [gradient,central,add false,add true,form_add hf,form_swap f _ u (u+v),
    form_swap f _ v (u+v),form_add hf,form_add hf,form_swap f _ v u]
  unfold gradient central
  grind

def vector (f : K → F) (j : Bool) : FiveSignal.Vec :=
  (gradient f j (basis r1),gradient f j (basis r2),gradient f j (basis r3))

theorem vector_at {f : K → F} (hf : AdditiveDegree 4 f) (j : Bool) (x : FiveSignal.Vec) :
    FiveLedger.dot3 x (vector f j) = gradient f j (lift x) :=
  (linear (additive hf j) x).symm

def signedOdd (a b : F) (j t s : Bool) :=
  if s then -FiveLedger.odd a b j t else FiveLedger.odd a b j t

theorem derivative {f : K → F} (hf : AdditiveDegree 4 f) (w : K)
    (h j t s : Bool) :
    diff w (col f (key h j t s)) 0 =
      FiveLedger.even (central f false w) (central f true w) h j t +
        signedOdd (odd f h w r0) (odd f h w r1) j t s := by
  obtain ⟨p,e⟩ := profile_fits (f := diff w f) (hf w)
  have eq (h : Bool) (r : Row) (s : Bool) :
      diff w (col f (h,r,s)) 0 = cell true p h r s := by
    rw [col_diff]
    exact e _ _ _
  have ce (u v : F) : -(u+v+(u + -v)) = u := by grind
  have od (u v : F) : (u + -v) - (u+v) = v := by grind
  have a : central f false w = p.1.1 := by
    simp only [central,key,eq]
    exact ce p.1.1 p.2.1.1
  have b : central f true w = p.1.2 := by
    simp only [central,key,eq]
    exact ce p.1.2 p.2.1.2
  have c : odd f h w r0 = (tailPair p h).1 := by
    simp only [odd,eq]
    exact od (evenPart p.1 h).1 (tailPair p h).1
  have d : odd f h w r1 = (tailPair p h).2 := by
    simp only [odd,eq]
    exact od (evenPart p.1 h).2 (tailPair p h).2
  rw [a,b,c,d,key,eq,cell_exact]
  cases s
  · rfl
  · exact (by decide : ∀ a b : F, a-b = a + -b) _ _

theorem correction (f : K → F) (u : K) (h j t : Bool) :
    FiveLedger.even (gradient f false u) (gradient f true u) h j t +
      (if !t then -form f (group h j) u u else form f (group h j) u u) =
      FiveLedger.even (central f false u) (central f true u) h j t :=
  (by decide +kernel : ∀ a b x y : F, ∀ h j t : Bool,
    FiveLedger.even (a + atDir (x,y) r0) (b + atDir (x,y) r1) h j t +
      (if !t then -atDir (x,y) (group h j) else atDir (x,y) (group h j)) =
      FiveLedger.even a b h j t) (central f false u) (central f true u)
        (bend f u u).1 (bend f u u).2 h j t

/-- All 16 labels share the same two gradient triples and use a single
six-trit constant word. The other coefficients are fixed by the code. -/
theorem representation {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat} (a : Models f n) :
    ∃ p : Coeff, ∀ h j t s x, col f (key h j t s) (lift x) =
      FiveLedger.expression n (vector f false) (vector f true) p.1.1 p.1.2
        (tailPair p h).1 (tailPair p h).2 h j t s x := by
  obtain ⟨p,c⟩ := at_origin hf a
  refine ⟨p,?_⟩
  intro h j t s x
  have d := derivative hf (lift x) h j t s
  rw [diff,show (0:K)+lift x = lift x by grind,c] at d
  have r := correction f (lift x) h j t
  simp only [FiveLedger.expression,FiveLedger.seed,FiveSignal.plus_read,FiveLedger.sign_read,form_read hf a,
    FiveLedger.row_read,odd_read hf a,Bool.false_eq_true,if_false,if_true,vector_at hf]
  unfold signedOdd at d
  grind

/-- The three centers in each first-coordinate fiber give identical
responses. This is where the period hypothesis is needed. -/
theorem quotient {f : K → F} (p : Period f (basis r0)) (k : Key) :
    fee f k = 3 * FiveLedger.count (fun x => col f k (lift x)) := by
  have fixed (a b c d : F) : col f k ⟨(a,b,c,d)⟩ = col f k (lift (b,c,d)) := by
    have e : ⟨(z,b,c,d)⟩ = lift (b,c,d) :=
      (by decide : ∀ b c d : F, (⟨(z,b,c,d)⟩ : K) = lift (b,c,d)) b c d
    have u : (⟨(o,b,c,d)⟩ : K) = ⟨(z,b,c,d)⟩ + basis r0 :=
      (by decide : ∀ b c d : F, (⟨(o,b,c,d)⟩ : K) = ⟨(z,b,c,d)⟩ + basis r0) b c d
    have v : (⟨(m,b,c,d)⟩ : K) = ⟨(o,b,c,d)⟩ + basis r0 :=
      (by decide : ∀ b c d : F, (⟨(m,b,c,d)⟩ : K) = ⟨(o,b,c,d)⟩ + basis r0) b c d
    rcases (by decide : ∀ x : F, x=z ∨ x=o ∨ x=m) a with rfl|rfl|rfl
    · rw [e]
    · rw [u,p,e]
    · rw [v,p,u,p,e]
  rw [fee,count_zero]
  have e : (fun v : V => loss (col f k ⟨v⟩)) =
      (fun v => loss (col f k (lift v.2))) := by
    funext v
    exact congrArg loss (fixed v.1 v.2.1 v.2.2.1 v.2.2.2)
  rw [mass,e]
  change sum3 (fun _ => FiveLedger.count (fun x => col f k (lift x))) = _
  exact (show ∀ a : Nat, a+a+a = 3*a by intro a; omega) _

theorem normalized_bound {f : K → F} (hf : AdditiveDegree 4 f)
    (per : Period f (basis r0)) {n : Nat} (a : Models f n) (listed : n ∈ FiveSignal.exceptional) :
    234 ≤ missed f := by
  obtain ⟨p,c⟩ := representation hf a
  let u := vector f false
  let v := vector f true
  have layer_eq (h : Bool) :
      layer (fee f) h = 3 * FiveLedger.side n u v p.1.1 p.1.2
        (tailPair p h).1 (tailPair p h).2 h := by
    have e (j t s : Bool) : fee f (key h j t s) =
        3 * FiveLedger.count (FiveLedger.expression n u v p.1.1 p.1.2
          (tailPair p h).1 (tailPair p h).2 h j t s) := by
      rw [quotient per]
      exact congrArg (fun g => 3 * FiveLedger.count g) (funext (c h j t s))
    have w : layer (fee f) h =
        FiveLedger.bothSum fun t => FiveLedger.bothSum fun j => FiveLedger.bothSum fun s =>
          fee f (key h j t s) := by
      unfold layer four FiveLedger.bothSum
      change fee f (h,r0,false) + fee f (h,r0,true) +
        (fee f (h,r1,false) + fee f (h,r1,true)) +
        (fee f (h,r2,false) + fee f (h,r2,true)) +
        (fee f (h,r3,false) + fee f (h,r3,true)) =
        fee f (h,r0,false) + fee f (h,r0,true) +
        (fee f (h,r1,false) + fee f (h,r1,true)) +
        (fee f (h,r2,false) + fee f (h,r2,true) +
        (fee f (h,r3,false) + fee f (h,r3,true)))
      omega
    rw [w]
    simp only [e,FiveLedger.side,FiveLedger.bothSum,Nat.mul_add]
  have cost := FiveLedger.ledger listed u v p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  rw [← total_fee,tally,layer_eq,layer_eq]
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left 3 cost

theorem quartic_lower {f : K → F} (hf : AdditiveDegree 4 f)
    (nf : ¬ AdditiveDegree 3 f) : 234 ≤ missed f := by
  by_cases low : missed f < 234
  · obtain ⟨g,i,d,_,q,per,y,r⟩ := twenty_five hf nf low
    rw [← q]
    exact normalized_bound d per (represent i.isLt y) r
  omega

/-- Sharp minimum for exact additive degree four, on the complete
family of unordered, six-distinct returns. -/
theorem exact_quartic_minimum :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ f : K → F, AdditiveDegree 4 f → ¬ AdditiveDegree 3 f → 234 ≤ missed f) ∧
    AdditiveDegree 4 FiveWitness.witness ∧ ¬ AdditiveDegree 3 FiveWitness.witness ∧
    missed FiveWitness.witness = 234 := by
  obtain ⟨a,b,c,_⟩ := FiveWitness.exact_degree_example
  exact ⟨a,b,c,fun _ => quartic_lower,FiveWitness.degree,FiveWitness.genuine,FiveWitness.count⟩

end FormalResearch.Discrete.FiveExact
