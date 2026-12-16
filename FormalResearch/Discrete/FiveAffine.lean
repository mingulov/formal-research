import FormalResearch.Discrete.FiveOrbit

/-!
All exact quartic minimizers have the same six-return responses as
affine semilinear images of one explicit check, up to an output sign.
The equivalence is modulo checks that vanish on every return, not an
identity of polynomial functions. The converse is proved as well.
-/
namespace FormalResearch.Discrete.FiveAffine
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuartic
open FiveNormalize FiveScreen FiveExact FiveOrbit

def model (b : Bool) (x : K) :=
  FiveWitness.witness (if b then fr x else x)

def factor (b s : Bool) : K :=
  if b then (if s then ⟨(1,1,1,2)⟩ else ⟨(2,2,2,1)⟩)
  else if s then ⟨(0,0,2,2)⟩ else ⟨(0,0,1,1)⟩

def canonical (b s : Bool) := reframe (model b) (factor b s) (!b) 0

def top (b : Bool) := if b then 392 else 92

def coeff (b s : Bool) : Coeff :=
  let e := if s then m else o
  if b then ((1,0),(0,0),(e,e)) else ((0,2),(0,0),(e,-e))

theorem factors : ∀ b s : Bool, factor b s ≠ 0 := by decide

theorem choices (n : Nat) (p : Coeff)
    (h : FiveAligned.Centered n p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) :
    ∃ b s : Bool, n=top b ∧ p=coeff b s := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
  simp only [FiveAligned.Centered] at h
  obtain ⟨rfl,rfl,ne,t⟩ := h
  have r := (by decide : ∀ e : F, e≠0 → e=o ∨ e=m) e ne
  rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases r with rfl|rfl <;> decide

private theorem skew {n : Nat} {g : K → F} (d : Vanishes n g)
    (p q : K → K) (add : ∀ x y, p (x+y) = p x + q y) (r : F) :
    Vanishes n (fun x => r*g (p x)) := by
  induction n generalizing g with
  | zero =>
    intro x
    change ∀ x, g x = 0 at d
    dsimp only
    rw [d]
    grind
  | succ n ih =>
    intro u
    have t : diff u (fun x => r*g (p x)) = (fun x => r*diff (q u) g (p x)) := by
      funext x
      simp only [diff,add]
      grind
    rw [t]
    exact ih (d (q u))

theorem model_degree (b : Bool) : AdditiveDegree 4 (model b) := by
  cases b
  · exact FiveWitness.degree
  have a (x y : K) : fr (x+y) = fr x + fr y := by
    rw [← cube,← cube,← cube]
    grind
  have t := skew FiveWitness.degree fr fr a o
  have e : model true = fun x => o * FiveWitness.witness (fr x) := by
    funext x
    exact (by decide : ∀ a : F, a=o*a) _
  rw [e]
  exact t

theorem canonical_degree (b s : Bool) : AdditiveDegree 4 (canonical b s) := by
  let r := if b then o else m
  have d := (FiveNormalize.degree (f := model b) (d := 4) (factors b s)).mpr (model_degree b)
  have e : canonical b s = fun x => r * rescale (model b) (factor b s) x := by
    funext x
    cases b <;> simp only [canonical,reframe,shift,Lean.Grind.AddCommMonoid.add_zero,r,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,shiftSign]
    exact (by decide : ∀ a : F, a=o*a) _
  rw [e]
  exact skew d (fun x => x) (fun x => x) (by intro x y; rfl) _

-- The tables are checked at every point against direct substitution
-- in the witness. They are used only to speed up the subsequent probes.
private def tab (b s : Bool) (x : K) : F :=
  let n := if b then
      (if s then 22940543147503651268637909153607400565
       else 295829446653793921399666227082445279661)
    else if s then 235465002268822591674675893963750819700
    else 142547406024637059523999742928173067234
  let v := x.vec
  let i := 27*v.1.val + 9*v.2.1.val + 3*v.2.2.1.val + v.2.2.2.val
  ⟨(n / 3^i)%3, Nat.mod_lt _ (by decide)⟩

private theorem tab_ok (b s : Bool) : canonical b s = tab b s := by
  funext x
  exact (by decide +kernel : ∀ b s : Bool, ∀ a c d e : F,
    canonical b s ⟨(a,c,d,e)⟩ = tab b s ⟨(a,c,d,e)⟩)
    b s x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

theorem chart (b s : Bool) : Models (canonical b s) (top b) := by
  rw [tab_ok]
  intro i
  exact (by decide +kernel : ∀ b s : Bool, ∀ i : Slot,
    FiveSignal.read (FiveSignal.signal i) (top b) = probes (tab b s) i) b s i

theorem centered (b s j : Bool) :
    vector (canonical b s) j = FiveAligned.zero := by
  rw [tab_ok]
  exact (by decide +kernel : ∀ b s j : Bool,
    vector (tab b s) j = FiveAligned.zero) b s j

theorem point_fees (b s h j t r : Bool) :
    col (canonical b s) (key h j t r) (lift FiveAligned.zero) =
    FiveLedger.expression (top b) FiveAligned.zero FiveAligned.zero (coeff b s).1.1
      (coeff b s).1.2 (tailPair (coeff b s) h).1 (tailPair (coeff b s) h).2
      h j t r FiveAligned.zero := by
  rw [tab_ok]
  exact (by decide +kernel : ∀ b s h j t r : Bool,
    col (tab b s) (key h j t r) (lift FiveAligned.zero) =
      FiveLedger.expression (top b) FiveAligned.zero FiveAligned.zero (coeff b s).1.1
        (coeff b s).1.2 (tailPair (coeff b s) h).1 (tailPair (coeff b s) h).2
        h j t r FiveAligned.zero) b s h j t r

theorem axis {f : K → F} (hf : AdditiveDegree 4 f) (u : K)
    (p : ∀ i, bend f (basis i) u = nilPair) : core f u := by
  let P := fun x => bend f x u = nilPair
  have d : Subspace P := by
    constructor
    · have t := bend_add hf 0 0 u
      rw [show (0:K)+0=0 by grind] at t
      exact (by decide : ∀ a b : F,
        (a,b) = pAdd (a,b) (a,b) → (a,b) = nilPair) _ _ t
    · intro x y h k
      unfold P at *
      rw [bend_add hf,h,k]
      rfl
    · intro x y h k
      unfold P at *
      have t := bend_add hf (x-y) y u
      rw [show x-y+y=x by grind,h,k] at t
      exact (by decide : ∀ a b : F,
        nilPair = pAdd (a,b) nilPair → (a,b) = nilPair) _ _ t
  have eq := (basis_full d p).trans (entire (P := fun _ => True) (fun _ => trivial)).symm
  exact fun x => volume_eq (fun _ _ => trivial) eq x trivial

theorem fixed (b s : Bool) : Period (canonical b s) (basis r0) := by
  have d := canonical_degree b s
  refine periodic d (axis d _ ?_) ?_
  · rw [tab_ok]
    exact (by decide +kernel : ∀ b s : Bool, ∀ i : Row,
      bend (tab b s) (basis i) (basis r0) = nilPair) b s
  · rw [tab_ok]
    intro k
    exact (by decide +kernel : ∀ b s h : Bool, ∀ j : Row, ∀ t : Bool,
      pulse (tab b s) (basis r0) (h,j,t) = 0) b s k.1 k.2.1 k.2.2

theorem realized (b s : Bool) :
    Describes (canonical b s) (top b) FiveAligned.zero FiveAligned.zero (coeff b s) := by
  obtain ⟨p,e⟩ := representation (canonical_degree b s) (chart b s)
  rw [centered,centered] at e
  intro h j t r x
  have eq := (e h j t r FiveAligned.zero).symm.trans (point_fees b s h j t r)
  rw [e]
  unfold FiveLedger.expression at *
  grind

theorem canonical_standard (b s : Bool) : Standard (canonical b s) := by
  refine ⟨fixed b s,top b,coeff b s,?_,realized b s⟩
  cases b <;> cases s <;> unfold FiveAligned.Centered <;> decide

theorem model_cost (b : Bool) : missed (model b) = 234 := by
  have t := standard_cost (canonical_standard b false)
  rwa [canonical,reframe_cost _ (factors b false)] at t

def EqualResponses (f g : K → F) := ∀ k x, col f k x = col g k x

private theorem lift_all {f : K → F} (p : Period f (basis r0)) (k : Key) (x : K) :
    col f k x = col f k (lift x.vec.2) := by
  rcases x with ⟨a,b,c,d⟩
  have e : (⟨(z,b,c,d)⟩ : K) = lift (b,c,d) :=
    (by decide : ∀ b c d : F, (⟨(z,b,c,d)⟩ : K) = lift (b,c,d)) b c d
  have u : (⟨(o,b,c,d)⟩ : K) = ⟨(z,b,c,d)⟩ + basis r0 :=
    (by decide : ∀ b c d : F, (⟨(o,b,c,d)⟩ : K) = ⟨(z,b,c,d)⟩ + basis r0) b c d
  have v : (⟨(m,b,c,d)⟩ : K) = ⟨(o,b,c,d)⟩ + basis r0 :=
    (by decide : ∀ b c d : F, (⟨(m,b,c,d)⟩ : K) = ⟨(o,b,c,d)⟩ + basis r0) b c d
  change col f k ⟨(a,b,c,d)⟩ = col f k (lift (b,c,d))
  rcases (by decide : ∀ x : F, x=z ∨ x=o ∨ x=m) a with rfl|rfl|rfl
  · rw [e]
  · rw [u,p,e]
  · rw [v,p,u,p,e]

theorem common_template {f : K → F} (e : Standard f) :
    ∃ b s, EqualResponses f (canonical b s) := by
  obtain ⟨hf,n,p,h,d⟩ := e
  obtain ⟨b,s,rfl,rfl⟩ := choices n p h
  refine ⟨b,s,?_⟩
  intro k x
  rw [lift_all hf,lift_all (fixed b s)]
  have label : ∃ h j t r, k = key h j t r :=
    (by decide : ∀ h : Bool, ∀ i : Row, ∀ r : Bool,
      ∃ a b c d, (h,i,r) = key a b c d) k.1 k.2.1 k.2.2
  obtain ⟨v,j,t,r,rfl⟩ := label
  rw [d,realized b s]

theorem congruent {f g : K → F} (h : EqualResponses f g)
    {a : K} (na : a≠0) (s : Bool) (w : K) :
    EqualResponses (reframe f a s w) (reframe g a s w) := by
  obtain ⟨p,_,_,e⟩ := rotate_keys na
  intro k x
  rw [reframe,reframe,shift_col,shift_col]
  split
  · rw [sign_col,sign_col,transport na (e k),transport na (e k),h]
  · rw [transport na (e k),transport na (e k),h]

theorem same_cost {f g : K → F} (h : EqualResponses f g) : missed f = missed g := by
  have e : fee f = fee g := by
    funext k
    unfold fee
    rw [show col f k=col g k from funext (h k)]
  rw [← total_fee,e,total_fee]

theorem value (f : K → F) (a : K) (s : Bool) (w x : K) :
    reframe f a s w x = (if s then m else o) * f ((x+w)*a) := by
  cases s
  · exact (by decide : ∀ a : F, a=o*a) _
  · rfl

theorem undo_frame {f : K → F} {a : K} (na : a≠0) (s : Bool) (w : K) :
    reframe (reframe f a s w) (inv a) s (-(w*a)) = f := by
  funext x
  rw [value,value]
  have h := inv_right na
  rw [show ((x + -(w*a))*inv a + w)*a = x by grind]
  exact (by decide : ∀ s : Bool, ∀ t : F,
    (if s then m else o)*((if s then m else o)*t)=t) s _

theorem join (g : K → F) (b a : K) (r s : Bool) (w : K) :
    reframe (reframe g b r 0) a s w = reframe g (a*b) (s != r) w := by
  funext x
  rw [value,value,value,show ((x+w)*a+0)*b=(x+w)*(a*b) by grind]
  exact (by decide : ∀ r s : Bool, ∀ t : F,
    (if s then m else o)*((if r then m else o)*t)=(if s != r then m else o)*t) _ _ _

/-- A single response orbit. The model is the explicit witness or the
witness precomposed with Frobenius. The remaining coordinates describe
an arbitrary nonzero dilation, output sign and translation. -/
theorem response_orbit {f : K → F} (hf : AdditiveDegree 4 f) :
    (¬ AdditiveDegree 3 f ∧ missed f = 234) ↔
      ∃ (b : Bool) (a : K) (s : Bool) (w : K), a≠0 ∧
        EqualResponses f (reframe (model b) a s w) := by
  constructor
  · intro p
    obtain ⟨a,s,w,na,q⟩ := (normal_form hf).mp p
    obtain ⟨b,t,h⟩ := common_template q
    have n : inv a ≠ 0 := by
      have u := inv_right na
      intro e
      rw [e,Lean.Grind.Semiring.mul_zero] at u
      exact (by decide : (0:K)≠1) u
    have y := congruent h n s (-(w*a))
    rw [undo_frame na,canonical,join] at y
    exact ⟨b,inv a*factor b t,s != !b,-(w*a),
      fun u => (not_or_intro n (factors b t)) (noZero u),y⟩
  · rintro ⟨b,a,s,w,n,h⟩
    have t := same_cost h
    rw [reframe_cost _ n,model_cost] at t
    refine ⟨?_,t⟩
    intro e
    have u := (gap e (by omega)).1
    omega

private theorem mono {n : Nat} {f : K → F} (h : Vanishes n f) :
    Vanishes (n+1) f := by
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

private theorem mixing (a : F) {n : Nat} {f g : K → F}
    (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (fun x => f x + a * g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    change f x + a * g x = 0
    rw [hf x, hg x]
    grind
  | succ n ih =>
    intro h
    have e : diff h (fun x => f x + a * g x) =
        (fun x => diff h f x + a * diff h g x) := by
      funext x
      unfold diff
      grind
    rw [e]
    exact ih (hf h) (hg h)


theorem image_degree (b : Bool) (a : K) (s : Bool) (w : K) :
    AdditiveDegree 4 (reframe (model b) a s w) := by
  have e : reframe (model b) a s w =
      fun x => (if s then m else o) * model b ((x+w)*a) := funext (value _ _ _ _)
  rw [e]
  exact skew (model_degree b) (fun x => (x+w)*a) (fun y => y*a)
    (by intro x y; grind) _

def Invisible (g : K → F) : Prop :=
  AdditiveDegree 3 g ∧ ∀ s : Six, Return s → checkSum g s = z

theorem invisible_diff {f g : K → F} (hf : AdditiveDegree 4 f) (hg : AdditiveDegree 4 g)
    (e : EqualResponses f g) : Invisible (fun x => f x-g x) := by
  have vanish (s : Six) (r : Return s) : checkSum (fun x => f x-g x) s = z := by
    obtain ⟨⟨v,k⟩,p⟩ := exhaust r
    have t : checkSum f s = checkSum g s := by
      calc
        _ = checkSum f (listing (v,k)) := output_perm p (coordinates f)
        _ = checkSum g (listing (v,k)) := e k ⟨v⟩
        _ = _ := (output_perm p (coordinates g)).symm
    simp only [checkSum] at t ⊢
    grind
  have d : AdditiveDegree 4 (fun x => f x-g x) := by
    have eq : (fun x => f x-g x) = fun x => f x + m*g x := by
      funext x
      exact (by decide : ∀ a b : F, a-b=a+m*b) _ _
    rw [eq]
    exact mixing m hf hg
  refine ⟨static_is_cubic d ?_,vanish⟩
  intro v
  funext h r s
  rw [at_label,at_label,vanish _ (block_return _ (dir_ne _)),
    vanish _ (block_return _ (dir_ne _))]

/-- Exact classification of functions. The invisible term must vanish
on every six-return, not just on those missed by the chosen model. -/
theorem classification (f : K → F) :
    (AdditiveDegree 4 f ∧ ¬ AdditiveDegree 3 f ∧ missed f = 234) ↔
    ∃ (b : Bool) (a : K) (s : Bool) (w : K) (g : K → F),
      a≠0 ∧ Invisible g ∧ ∀ x, f x = reframe (model b) a s w x + g x := by
  constructor
  · rintro ⟨hf,p⟩
    obtain ⟨b,a,s,w,ne,e⟩ := (response_orbit hf).mp p
    exact ⟨b,a,s,w,_,ne,invisible_diff hf (image_degree b a s w) e,by intro x; grind⟩
  · rintro ⟨b,a,s,w,g,ne,⟨d,t⟩,e⟩
    have hf : AdditiveDegree 4 f := by
      have r : f = fun x => reframe (model b) a s w x + o*g x := by
        funext x
        rw [e,show o*g x = g x by exact Lean.Grind.Semiring.one_mul _]
      rw [r]
      exact mixing o (image_degree b a s w) (mono d)
    refine ⟨hf,(response_orbit hf).mpr ⟨b,a,s,w,ne,?_⟩⟩
    intro k x
    have y := t _ (block_return x (dir_ne k))
    change checkSum f (block x (dir k)) = checkSum (reframe (model b) a s w) (block x (dir k))
    simp only [checkSum,e] at y ⊢
    grind

end FormalResearch.Discrete.FiveAffine
