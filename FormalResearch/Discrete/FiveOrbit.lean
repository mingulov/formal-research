import FormalResearch.Discrete.FiveAligned
import FormalResearch.Discrete.FiveShear
import FormalResearch.Discrete.FiveExact

/-!
For exact quartics, equality is equivalent to a normal form for the
entire array of responses, after rescaling inputs, choosing an output
sign and translating inputs. No periodicity of the check itself is used.
-/
namespace FormalResearch.Discrete.FiveOrbit
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuartic
open FiveNormalize FiveScreen FiveExact

def shift (f : K → F) (w x : K) := f (x+w)

def reframe (f : K → F) (a : K) (s : Bool) (w : K) :=
  shift (if s then shiftSign (rescale f a) else rescale f a) w

theorem shift_col (f : K → F) (w : K) (k : Key) (x : K) :
    col (shift f w) k x = col f k (x+w) := by
  have h : shift f w = (fun u => f u + diff w f u) := by
    funext u
    unfold shift diff
    grind
  have e : col (shift f w) k x = col f k x + col (diff w f) k x := by
    rw [h]
    simp only [col,at_label,checkSum]
    grind
  rw [e,← col_diff,diff]
  grind

theorem shift_cost (f : K → F) (w : K) :
    missed (shift f w) = missed f := by
  have e : fee (shift f w) = fee f := by
    funext k
    simp only [fee,count_zero,shift_col]
    exact mass_shift (fun x => loss (col f k x)) w
  rw [← total_fee,e,total_fee]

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

theorem reframe_cost (f : K → F) {a : K} (ne : a≠0) (s : Bool) (w : K) :
    missed (reframe f a s w) = missed f := by
  rw [reframe,shift_cost]
  split
  · rw [sign_cost,FiveNormalize.cost ne]
  · rw [FiveNormalize.cost ne]

private theorem translate {n : Nat} {f : K → F} (e : Vanishes n f) (w : K) :
    Vanishes n (shift f w) := by
  induction n generalizing f with
  | zero => exact fun x => e (x+w)
  | succ n ih =>
    intro v
    have t : diff v (shift f w) = shift (diff v f) w := by
      funext x
      unfold diff shift
      rw [show x+v+w=x+w+v by grind]
    rw [t]
    exact ih (e v)

theorem translated_model {f : K → F} (hf : AdditiveDegree 4 f) {n : Nat}
    (a : Models f n) (w : K) : Models (shift f w) n := by
  have h : shift f w = (fun u => f u + diff w f u) := by
    funext u
    unfold shift diff
    grind
  intro i
  rw [h,probes_add,probes_cubic (hf w),a]
  exact (by decide : ∀ b : F, b=b+z) _

theorem shift_period {f : K → F} {u : K} (p : Period f u) (w : K) :
    Period (shift f w) u := by
  intro k x
  rw [shift_col,shift_col,show x+u+w=x+w+u by grind,p]

theorem gradient_shift {f : K → F} (hf : AdditiveDegree 4 f)
    {n : Nat} (a : Models f n) (j : Bool) (x t : FiveSignal.Vec) :
    gradient (shift f (-(lift t))) j (lift x) =
      gradient f j (lift x) - FiveSignal.read (FiveSignal.bendAt false j x t) n := by
  have d (s : Bool) :
      diff (lift x) (col (shift f (-(lift t))) (key false j false s)) 0 =
      diff (lift x) (col f (key false j false s)) 0 - form f (group false j) (lift x) (lift t) := by
    have r := col_bend hf (key false j false s) (lift t) (lift x) (-(lift t))
    simp only [key,sign_form,Bool.false_eq_true,if_false,form_swap f _ (lift t) (lift x)] at r
    rw [diff,show -lift t+lift t=0 by grind] at r
    have e : diff (lift x) (col (shift f (-(lift t))) (key false j false s)) 0 =
        diff (lift x) (col f (key false j false s)) (-(lift t)) := by
      rw [diff,shift_col,shift_col,diff,show (0:K)+lift x + -lift t = -lift t+lift x by grind,
        show (0:K) + -lift t = -lift t by grind]
    rw [e]
    unfold key
    grind
  have g : AdditiveDegree 4 (shift f (-(lift t))) := translate hf _
  unfold gradient central
  rw [d,d,← form_read g (translated_model hf a _) false j x x,
    ← form_read hf a false j x x,form_read hf a false j x t]
  grind

theorem flatten {f : K → F} (hf : AdditiveDegree 4 f)
    {n : Nat} (a : Models f n) {j : Bool} {t : FiveSignal.Vec}
    (h : FiveAligned.frame n t j = vector f j) :
    vector (shift f (-(lift t))) j = FiveAligned.zero := by
  have u := gradient_shift hf a j FiveSignal.e1 t
  have v := gradient_shift hf a j FiveSignal.e2 t
  have w := gradient_shift hf a j FiveSignal.e3 t
  rw [show lift FiveSignal.e1 = basis r1 by decide] at u
  rw [show lift FiveSignal.e2 = basis r2 by decide] at v
  rw [show lift FiveSignal.e3 = basis r3 by decide] at w
  unfold FiveAligned.frame vector at h
  simp only [Prod.mk.injEq] at h
  unfold vector FiveAligned.zero
  rw [u,v,w,h.1,h.2.1,h.2.2]
  grind

def Describes (f : K → F) (n : Nat) (u v : FiveSignal.Vec) (p : Coeff) :=
  ∀ h j t s x, col f (key h j t s) (lift x) =
    FiveLedger.expression n u v p.1.1 p.1.2 (tailPair p h).1 (tailPair p h).2 h j t s x

theorem evaluate {f : K → F} (per : Period f (basis r0))
    {n : Nat} {u v : FiveSignal.Vec} {p : Coeff} (c : Describes f n u v p) :
    missed f = 3 * (FiveLedger.side n u v p.1.1 p.1.2 p.2.1.1 p.2.1.2 false +
      FiveLedger.side n u v p.1.1 p.1.2 p.2.2.1 p.2.2.2 true) := by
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
  rw [← total_fee,tally,layer_eq,layer_eq,Nat.mul_add]
  rfl

def Standard (f : K → F) : Prop :=
  Period f (basis r0) ∧ ∃ (n : Nat) (p : Coeff),
    FiveAligned.Centered n p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 ∧
    Describes f n FiveAligned.zero FiveAligned.zero p

theorem standard_cost {f : K → F} (q : Standard f) : missed f = 234 := by
  obtain ⟨p,n,c,h,d⟩ := q
  have t : n=92 ∨ n=392 := by unfold FiveAligned.Centered at h; omega
  rw [evaluate p d,(FiveAligned.centered n t _ _ _ _ _ _).mpr h]

theorem center {f : K → F} (hf : AdditiveDegree 4 f) (per : Period f (basis r0))
    {n : Nat} (hn : n < 1093) (a : Models f n) (eq : missed f = 234) :
    ∃ w, Standard (shift f w) := by
  have b := packing_bound hf per a
  obtain ⟨p,c⟩ := representation hf a
  have t := evaluate per (p := p) (n := n) (u := vector f false) (v := vector f true) c
  obtain ⟨r,x,y,z,p₀,p₁⟩ := FiveAligned.screen_endpoint hn (by omega)
    (vector f false) (vector f true) p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 (by omega)
  let w := -(lift (x,y,z))
  have hs : AdditiveDegree 4 (shift f w) := translate hf w
  obtain ⟨q,d⟩ := representation hs (translated_model hf a w)
  rw [show vector (shift f w) false = FiveAligned.zero from flatten hf a p₀,
    show vector (shift f w) true = FiveAligned.zero from flatten hf a p₁] at d
  have s := shift_period per w
  refine ⟨w,s,n,q,?_,d⟩
  apply (FiveAligned.centered n r _ _ _ _ _ _).mp
  have e := evaluate s (p := q) (n := n) (u := FiveAligned.zero) (v := FiveAligned.zero) d
  rw [shift_cost,eq] at e
  omega

/-- The normal form is an equivalence for the sixteen response functions,
not a literal polynomial identity for the check. -/
theorem normal_form {f : K → F} (hf : AdditiveDegree 4 f) :
    (¬ AdditiveDegree 3 f ∧ missed f = 234) ↔
    ∃ (a : K) (s : Bool) (w : K), a≠0 ∧ Standard (reframe f a s w) := by
  constructor
  · rintro ⟨nf,eq⟩
    obtain ⟨u,ne,p⟩ := FiveShear.period_at_threshold hf nf (by omega)
    obtain ⟨a,na,per⟩ := normalize ne p
    let g := rescale f a
    have d : AdditiveDegree 4 g := (FiveNormalize.degree na).mpr hf
    have q : code g ≠ 1093 := fun t => nf ((FiveNormalize.degree na).mp ((code_iff d per).mp t))
    have n : missed g = 234 := (FiveNormalize.cost na f).trans eq
    have m (y : K → F) (hy : AdditiveDegree 4 y) (r : Period y (basis r0))
        (lo : code y < 1093) (e : missed y = 234) : ∃ w, Standard (shift y w) := by
      apply center hy r lo _ e
      apply represent lo
      rw [code,number_left]
      exact seven hy r
    by_cases lo : code g < 1093
    · obtain ⟨w,t⟩ := m g d per lo n
      exact ⟨a,false,w,na,t⟩
    have r : Period (shiftSign g) (basis r0) := by
      intro k x
      rw [sign_col,sign_col,per]
    have h := opposite g
    obtain ⟨w,t⟩ := m (shiftSign g) (shifted d) r (by omega) ((sign_cost g).trans n)
    exact ⟨a,true,w,na,t⟩
  · rintro ⟨a,s,w,na,h⟩
    have t := standard_cost h
    rw [reframe_cost f na] at t
    refine ⟨?_,t⟩
    intro e
    have r := (gap e (by omega)).1
    omega

end FormalResearch.Discrete.FiveOrbit
