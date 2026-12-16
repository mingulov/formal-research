import FormalResearch.Discrete.FivePlane
import FormalResearch.Discrete.FiveWitness

/-!
Level sets of quadratic functions on the four-dimensional ternary
space. Autocorrelation counts the ordered equal-value pairs two ways;
radical directions account for the whole excess over 81²/3.
-/
namespace FormalResearch.Discrete.FivePolar
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum FivePlane

def count (g : K → F) (t : F) := mass fun x => loss (g x - t)

theorem count_zero (g : K → F) : count g z = mass (fun x => loss (g x)) := by
  unfold count
  exact congrArg mass (funext fun x => (by decide : ∀ a : F, loss (a-z) = loss a) (g x))

theorem counts_add (g : K → F) : count g z + count g o + count g m = 81 := by
  unfold count
  rw [← mass_add,← mass_add]
  have e : (fun x => loss (g x-z) + loss (g x-o) + loss (g x-m)) = fun _ => 1 := by
    funext x
    exact (by decide : ∀ a : F, loss (a-z) + loss (a-o) + loss (a-m) = 1) _
  rw [e,mass_const]

theorem swap (f : K → K → Nat) :
    mass (fun x => mass (f x)) = mass (fun y => mass (fun x => f x y)) := by
  change allCenters (fun v => mass (f ⟨v⟩)) =
    mass (fun y => allCenters fun v => f ⟨v⟩ y)
  simp only [allCenters,sum3,mass_add]

private theorem mass_right (f : K → Nat) (a : Nat) :
    mass (fun x => f x * a) = (mass f)*a := by
  simp only [Nat.mul_comm _ a,mass_scale]

theorem collisions (g : K → F) :
    mass (fun u => count (diff u g) z) =
    count g z * count g z + count g o * count g o + count g m * count g m := by
  simp only [count_zero]
  have e : (fun u => mass (fun x => loss (diff u g x))) =
      fun u => mass (fun x => loss (g (x+u)-g x)) := rfl
  rw [e,swap (fun u x => loss (g (x+u)-g x))]
  have row (x : K) : mass (fun u => loss (g (x+u)-g x)) =
      loss (g x-z) * count g z + loss (g x-o)*count g o + loss (g x-m)*count g m := by
    have a : (fun u => loss (g (x+u)-g x)) =
        fun u => loss (g (u+x)-g x) := by
      funext u
      rw [show x+u=u+x by grind]
    rw [a,mass_shift (fun y => loss (g y-g x))]
    have law : (fun y => loss (g y-g x)) = fun y =>
        loss (g x-z)*loss (g y-z) + loss (g x-o)*loss (g y-o) +
          loss (g x-m)*loss (g y-m) := by
      funext y
      exact (by decide : ∀ a b : F, loss (b-a) = loss (a-z)*loss (b-z) +
        loss (a-o)*loss (b-o) + loss (a-m)*loss (b-m)) _ _
    rw [law,mass_add,mass_add,mass_scale,mass_scale,mass_scale]
    rfl
  rw [funext row,mass_add,mass_add,mass_right,mass_right,mass_right]
  simp only [count]
  simp only [(by decide : ∀ x : F, x-z=x)]

def Radical (g : K → F) (u : K) := ∀ v, diff v (diff u g) 0 = z
def Degenerate (g : K → F) := ∃ u : K, u ≠ 0 ∧ Radical g u
def Balanced (g : K → F) := ∀ t, count g t = 27

theorem translated {g : K → F} {u : K} (hu : Radical g u) (x : K) :
    g (x+u) = g x + diff u g 0 := by
  have h := hu x
  unfold diff at *
  rw [show (0:K)+x=x by grind] at h
  grind

theorem radical_shift {g : K → F} {u : K} (hu : Radical g u)
    (h : diff u g 0 ≠ z) : Balanced g := by
  intro t
  have e : ray u (fun y => loss (g y - t)) = fun _ => 1 := by
    funext x
    unfold ray
    dsimp only
    rw [translated hu (x+u),translated hu x]
    exact (by decide : ∀ a d t : F, d≠z →
      loss (a-t)+loss (a+d-t)+loss (a+d+d-t)=1) _ _ t h
  have r := congrArg mass e
  rw [mass_ray,mass_const] at r
  unfold count
  omega

theorem regular {g : K → F} (h : ¬ Balanced g) {u : K}
    (hu : Radical g u) : diff u g 0 = z :=
  Classical.byContradiction (fun r => h (radical_shift hu r))

theorem affine_count {g : K → F} (hg : AdditiveDegree 1 g)
    (u : K) (ne : diff u g 0 ≠ z) (t : F) : count g t = 27 :=
  radical_shift (fun v => hg u v 0) ne t

open Classical in
noncomputable def flag (P : K → Prop) (x : K) : Nat := if P x then 1 else 0
noncomputable def vol (P : K → Prop) := mass (flag P)

theorem vol_mono {P Q : K → Prop} (h : ∀ x, P x → Q x) : vol P ≤ vol Q := by
  apply mass_mono
  intro x
  by_cases p : P x
  · simp [flag,p,h x p]
  · simp [flag,p]

theorem singleton (x : K) : vol (fun y => y=x) = 1 := by
  have e : flag (fun y => y=x) = fun y => if y+(-x)=0 then 1 else 0 := by
    funext y
    by_cases p : y=x
    · simp [flag,p,show x+(-x)=0 by grind]
    · simp [flag,p,show y+(-x)≠0 by grind]
  unfold vol
  rw [e,mass_shift (fun y => if y=0 then 1 else 0)]
  decide +kernel

theorem positive {P : K → Prop} {x : K} (h : P x) : 1 ≤ vol P := by
  rw [← singleton x]
  exact vol_mono (fun y e => e.symm ▸ h)

structure Subspace (R : K → Prop) : Prop where
  origin : R 0
  add : ∀ {x y}, R x → R y → R (x+y)
  sub : ∀ {x y}, R x → R y → R (x-y)

private theorem remove {R P : K → Prop}
    (inv : ∀ x v, R v → (P (x+v) ↔ P x)) {a : K} (p : P a) :
    vol P = vol (fun x => P x ∧ ¬ R (x-a)) + vol R := by
  have e : flag P = fun x =>
      flag (fun t => P t ∧ ¬ R (t-a)) x + flag R (x+(-a)) := by
    funext x
    rw [show x+(-a)=x-a by grind]
    by_cases v : R (x-a)
    · have q := (inv a (x-a) v).mpr p
      rw [show a+(x-a)=x by grind] at q
      simp [flag,q,v]
    · have q : (P x ∧ ¬ R (x-a)) ↔ P x := ⟨And.left,fun hx => ⟨hx,v⟩⟩
      simp [flag,v]
      by_cases t : P x
      · exact (if_pos t).trans (if_pos (q.mpr t)).symm
      · exact (if_neg t).trans (if_neg (fun u => t (q.mp u))).symm
  unfold vol
  rw [e,mass_add,mass_shift]

private theorem invariant_divides {R : K → Prop} (h : Subspace R)
    (n : Nat) (P : K → Prop) (size : vol P = n)
    (inv : ∀ x v, R v → (P (x+v) ↔ P x)) : vol R ∣ n := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases t : ∃ a, P a
    · obtain ⟨a,p⟩ := t
      have eq := remove inv p
      let Q (x : K) := P x ∧ ¬ R (x-a)
      have small : vol Q < n := by
        have pos := positive h.origin
        change vol P = vol Q + vol R at eq
        omega
      have iq (x v : K) (u : R v) : Q (x+v) ↔ Q x := by
        unfold Q
        rw [inv x v u,show x+v-a=x-a+v by grind]
        have e : R (x-a+v) ↔ R (x-a) := by
          constructor
          · intro w
            simpa only [show x-a+v-v=x-a by grind] using h.sub w u
          · exact fun w => h.add w u
        rw [e]
      rw [← size,eq]
      exact Nat.dvd_add (ih _ small Q rfl iq) (Nat.dvd_refl _)
    · have eq : flag P = fun _ => 0 := by
        funext x
        simp [flag,show ¬ P x from fun p => t ⟨x,p⟩]
      rw [← size,show vol P = mass (flag P) from rfl,eq,mass_const,Nat.mul_zero]
      exact Nat.dvd_zero _

theorem volume_divides {R : K → Prop} (h : Subspace R) : vol R ∣ 81 := by
  apply invariant_divides h 81 (fun _ => True)
  · have e : flag (fun _ => True) = fun _ => 1 := by funext x; simp [flag]
    rw [vol,e,mass_const]
  · exact fun _ _ _ => Iff.rfl

theorem dimensions {R : K → Prop} (h : Subspace R) :
    vol R = 1 ∨ vol R = 3 ∨ vol R = 9 ∨ vol R = 27 ∨ vol R = 81 := by
  have d := volume_divides h
  have le : vol R < 82 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)
  exact (by decide : ∀ n : Fin 82, n.val ∣ 81 →
    n.val=1 ∨ n.val=3 ∨ n.val=9 ∨ n.val=27 ∨ n.val=81) ⟨_,le⟩ d

theorem radical_subspace (g : K → F) : Subspace (Radical g) := by
  have law (u : K) : Radical g u ↔ ∃ t, ∀ x : K, g (x+u) = g x+t := by
    constructor
    · intro h
      exact ⟨_, translated h⟩
    · rintro ⟨t,h⟩ v
      unfold diff
      rw [h,h]
      grind
  constructor
  · rw [law]
    exact ⟨0,fun x => by rw [show x+(0:K)=x by grind]; grind⟩
  · intro u v hu hv
    rw [law]
    refine ⟨diff u g 0 + diff v g 0,?_⟩
    intro x
    rw [show x+(u+v)=x+u+v by grind,translated hv,translated hu]
    grind
  · intro u v hu hv
    rw [law]
    refine ⟨diff u g 0 - diff v g 0,?_⟩
    intro x
    have t := translated hv (x+(u-v))
    rw [show x+(u-v)+v=x+u by grind,translated hu] at t
    grind

theorem norm {g : K → F} (hg : AdditiveDegree 2 g) (h : ¬ Balanced g) :
    count g z * count g z + count g o * count g o + count g m * count g m =
      2187 + 54 * vol (Radical g) := by
  have eq (u : K) : count (diff u g) z = 27 + 54 * flag (Radical g) u := by
    by_cases a : Radical g u
    · have e : diff u g = fun _ => z := by
        funext x
        change g (x+u)-g x = z
        rw [translated a,regular h a]
        grind
      rw [e,count_zero,mass_const]
      simp [flag,a,loss,z]
    · have t : ∃ v, diff v (diff u g) 0 ≠ z :=
        Classical.byContradiction (fun q => a fun v =>
          Classical.byContradiction (fun e => q ⟨v,e⟩))
      obtain ⟨v,hv⟩ := t
      rw [affine_count (g := diff u g) (hg u) v hv]
      simp [flag,a]
  rw [← collisions,funext eq,mass_add,mass_const,mass_scale]
  rfl

theorem multiple {P : K → Prop} {u v : K} (a : P u) (b : P v) (n : u ≠ v) :
    2 ≤ vol P := by
  have e (x : K) : flag (fun y => y=u) x + flag (fun y => y=v) x ≤ flag P x := by
    by_cases r : x=u
    · subst x
      simp [flag,n,a]
    by_cases t : x=v
    · subst x
      simp [flag,r,b]
    simp [flag,r,t]
  have h := mass_mono e
  rw [mass_add] at h
  change vol (fun y => y=u) + vol (fun y => y=v) ≤ vol P at h
  rwa [singleton,singleton] at h

theorem singular_size {g : K → F} (h : Degenerate g) : 2 ≤ vol (Radical g) := by
  obtain ⟨u,ne,t⟩ := h
  exact multiple t (radical_subspace g).origin ne

-- All possible individual level sizes, indexed by the radical order.
abbrev SizeCase (r a : Nat) :=
  (r=1 ∧ (a=21 ∨ a=24 ∨ a=30 ∨ a=33)) ∨
  (r=3 ∧ (a=18 ∨ a=27 ∨ a=36)) ∨
  (r=9 ∧ (a=9 ∨ a=18 ∨ a=36 ∨ a=45)) ∨
  (r=27 ∧ (a=0 ∨ a=27 ∨ a=54)) ∨
  (r=81 ∧ (a=0 ∨ a=81))

private theorem norm_table : ∀ x y : Fin 82,
    let a := x.val; let b := y.val; let c := 81-a-b
    let s := a*a + b*b + c*c
    let r := (s-2187)/54
    a+b ≤ 81 → s = 2187 + 54*r → (r=1 ∨ r=3 ∨ r=9 ∨ r=27 ∨ r=81) →
    SizeCase r a ∧ a%9 = b%9 ∧ a%9 = c%9 := by decide +kernel

theorem levels {g : K → F} (hg : AdditiveDegree 2 g) :
    (Balanced g ∨ SizeCase (vol (Radical g)) (count g z)) ∧
      ∀ t, count g t % 9 = count g z % 9 := by
  by_cases h : Balanced g
  · exact ⟨Or.inl h,fun t => by rw [h,h]⟩
  let a := count g z
  let b := count g o
  let c := count g m
  let r := vol (Radical g)
  have s : a+b+c = 81 := counts_add g
  have p : a*a+b*b+c*c = 2187 + 54*r := norm hg h
  have t := norm_table ⟨a,by omega⟩ ⟨b,by omega⟩
  dsimp only at t
  rw [show 81-a-b=c by omega,show (a*a+b*b+c*c-2187)/54=r by omega] at t
  obtain ⟨hr,ho,hm⟩ := t (by omega) p (dimensions (radical_subspace g))
  refine ⟨Or.inr hr,?_⟩
  intro y
  rcases (by decide : ∀ i : F, i=z ∨ i=o ∨ i=m) y with rfl|rfl|rfl
  · rfl
  · exact ho.symm
  · exact hm.symm

theorem singular_mod {g : K → F} (hg : AdditiveDegree 2 g) (h : Degenerate g) :
    count g z % 9 = 0 := by
  have n := singular_size h
  rcases (levels hg).1 with b|t
  · rw [b]
  · unfold SizeCase at t
    omega

theorem floors {g : K → F} (hg : AdditiveDegree 2 g) :
    (vol (Radical g) ≤ 1 → 21 ≤ count g z) ∧
    (vol (Radical g) ≤ 3 → 18 ≤ count g z) ∧
    (vol (Radical g) ≤ 9 → 9 ≤ count g z) := by
  rcases (levels hg).1 with b|t
  · rw [b]
    omega
  · unfold SizeCase at t
    omega

def Same (g h : K → F) :=
  ∀ u v x, diff u (diff v g) x = diff u (diff v h) x

theorem same_radical {g h : K → F} (e : Same g h) :
    Radical g = Radical h := by
  funext u
  apply propext
  unfold Radical
  unfold Same at e
  simp only [e]

-- The mixed difference of these two rows controls the location
-- of a translating center. No choice of a field basis is needed.
def residual (g h : K → F) (x u : K) := g (x+u) - g x - (h u - h 0)

private theorem regular_row {g h : K → F} (hg : AdditiveDegree 2 g)
    (e : Same g h) (x : K) : AdditiveDegree 1 (residual g h x) := by
  intro v u y
  have a : diff (x+y) (diff u (diff v g)) 0 = z := hg v u (x+y) 0
  have b : diff y (diff u (diff v g)) 0 = z := hg v u y 0
  change diff u (diff v g) (0+(x+y)) - diff u (diff v g) 0 = z at a
  change diff u (diff v g) (0+y) - diff u (diff v g) 0 = z at b
  rw [show (0:K)+(x+y)=x+y by grind] at a
  rw [show (0:K)+y=y by grind] at b
  have d : diff u (diff v g) (x+y) = diff u (diff v h) y := by
    rw [← e]
    grind
  unfold diff at d ⊢
  unfold residual
  rw [show x+(y+u+v)=(x+y)+u+v by grind,show x+(y+u)=x+y+u by grind,
    show x+(y+v)=x+y+v by grind]
  grind

private theorem regular_column {g h : K → F} (hg : AdditiveDegree 2 g)
    (u : K) : AdditiveDegree 1 (fun x => residual g h x u) := by
  intro v w x
  have a : diff w (diff v (diff u g)) x = z := hg u v w x
  unfold diff at *
  simp only [residual]
  grind

theorem translated_equiv {g h : K → F} (hg : AdditiveDegree 2 g)
    (e : Same g h) (nd : ¬ Degenerate g) :
    ∃ x, ∀ u, residual g h x u = z := by
  apply Classical.byContradiction
  intro no
  have row (x : K) : mass (fun u => loss (residual g h x u)) = 27 := by
    have ne : ∃ u, residual g h x u ≠ z :=
      Classical.byContradiction (fun k => no ⟨x,fun u =>
        Classical.byContradiction (fun p => k ⟨u,p⟩)⟩)
    obtain ⟨u,t⟩ := ne
    have dq : diff u (residual g h x) 0 ≠ z := by
      have d : residual g h x 0 = z := by
        unfold residual
        rw [show x+(0:K)=x by grind]
        grind
      rw [diff,d,show (0:K)+u=u by grind]
      grind
    rw [← count_zero]
    exact affine_count (regular_row hg e x) u dq z
  have column (u : K) : mass (fun x => loss (residual g h x u)) =
      27 + 54 * flag (fun t => t=0) u := by
    by_cases a : u=0
    · subst u
      have d : (fun x => residual g h x 0) = fun _ => z := by
        funext x
        unfold residual
        rw [show x+(0:K)=x by grind]
        grind
      have q := congrArg (fun f : K → F => mass fun x => loss (f x)) d
      rw [q,mass_const]
      simp [flag,loss,z]
    · have p : ∃ v, diff v (diff u g) 0 ≠ z :=
        Classical.byContradiction (fun q => nd ⟨u,a,fun v =>
          Classical.byContradiction (fun m => q ⟨v,m⟩)⟩)
      obtain ⟨v,hv⟩ := p
      have dv : diff v (fun x => residual g h x u) 0 ≠ z := by
        unfold diff at *
        simp only [residual]
        grind
      have y := affine_count (regular_column (h := h) hg u) v dv z
      rw [count_zero] at y
      simp [flag,a,y]
  have n := swap (fun x u => loss (residual g h x u))
  rw [funext row,funext column,mass_add,mass_const,mass_scale] at n
  have t : mass (flag (fun t => t=0)) = 1 := singleton 0
  omega

theorem same_mod {g h : K → F} (hg : AdditiveDegree 2 g)
    (hh : AdditiveDegree 2 h) (e : Same g h) : count g z % 9 = count h z % 9 := by
  by_cases d : Degenerate g
  · have t : Degenerate h := by
      unfold Degenerate at *
      rw [← same_radical e]
      exact d
    rw [singular_mod hg d,singular_mod hh t]
  obtain ⟨x,hx⟩ := translated_equiv hg e d
  have a : h = fun u => g (u+x) - (g x-h 0) := by
    funext u
    have p := hx u
    unfold residual at p
    rw [show x+u=u+x by grind] at p
    grind
  have c : count h z = count g (g x-h 0) := by
    rw [count_zero]
    conv => lhs; rw [a]
    exact mass_shift (fun y => loss (g y - (g x-h 0))) x
  rw [c,(levels hg).2 (g x-h 0)]

/-- Zero-loss counts for the sixteen columns. -/
def fee (f : K → F) (k : Key) := count (col f k) z

theorem total_fee (f : K → F) : tally (fee f) = missed f := by
  rw [← mass_cost]
  change _ = mass (fun x => tally (fun k => loss (col f k x)))
  simp only [tally,layer,four,mass_add,fee,count_zero]

theorem quadratic {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) :
    AdditiveDegree 2 (col f k) := by
  intro u v w x
  change diff v (diff u (col f k)) (x+w) - diff v (diff u (col f k)) x = 0
  rw [col_bend hf,col_bend hf]
  grind

private theorem sum_mod {n a b x y : Nat} (h : a%n=x%n) (t : b%n=y%n) :
    (a+b)%n=(x+y)%n := by rw [Nat.add_mod,Nat.add_mod x,h,t]

theorem tally_mod {n : Nat} {f g : Key → Nat} (h : ∀ k, f k%n=g k%n) :
    tally f%n=tally g%n := by
  have a (b : Bool) (i : Row) :
      (f (b,i,false)+f (b,i,true))%n = (g (b,i,false)+g (b,i,true))%n :=
    sum_mod (h _) (h _)
  have t (b : Bool) : layer f b%n=layer g b%n :=
    sum_mod (sum_mod (sum_mod (a b _) (a b _)) (a b _)) (a b _)
  exact sum_mod (t false) (t true)

theorem three_dvd {f : K → F} (hf : AdditiveDegree 4 f) : 3 ∣ missed f := by
  rw [Nat.dvd_iff_mod_eq_zero,← total_fee]
  have e (k : Key) : fee f k % 3 = 0 % 3 := by
    unfold fee
    rcases (levels (quadratic hf k)).1 with h|t
    · rw [h]
    · unfold SizeCase at t
      omega
  exact tally_mod (g := fun _ => 0) e

private theorem difference (f g : K → F) (u : K) :
    diff u (fun x => f x - g x) = (fun x => diff u f x - diff u g x) := by
  funext x
  unfold diff
  grind

theorem same_bend {f g : K → F} (h : AdditiveDegree 3 (fun x => f x - g x)) :
    bend f = bend g := by
  funext u v
  have e (r : Row) :
      profile (diff u (diff v f)) 0 false r false =
        profile (diff u (diff v g)) 0 false r false := by
    have a : AdditiveDegree 1 (fun x => diff u (diff v f) x - diff u (diff v g) x) := by
      rw [← difference,← difference]
      exact h v u
    have t := linear_zero a (block_return 0 (dir_ne (false,r,false)))
    rw [at_label,at_label]
    unfold checkSum at *
    grind
  exact Prod.ext (e r0) (e r1)

/-- Each individual label cost, not merely the total, is invariant
modulo nine under addition of an arbitrary cubic. -/
theorem label_mod {f g : K → F} (hf : AdditiveDegree 4 f) (hg : AdditiveDegree 4 g)
    (e : bend f = bend g) (k : Key) : fee f k % 9 = fee g k % 9 := by
  apply same_mod (quadratic hf k) (quadratic hg k)
  intro u v x
  rw [col_bend hf,col_bend hg,e]

theorem spectrum_mod :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ f : K → F, AdditiveDegree 4 f → 3 ∣ missed f) ∧
    (∀ f g : K → F, AdditiveDegree 4 f → AdditiveDegree 4 g →
       AdditiveDegree 3 (fun x => f x - g x) →
       missed f % 9 = missed g % 9 ∧ ∀ k, fee f k % 9 = fee g k % 9) := by
  obtain ⟨l,d,e,_⟩ := exact_spectra
  refine ⟨l,d,e,fun _ => three_dvd,?_⟩
  intro f g hf hg hc
  have h := label_mod hf hg (same_bend hc)
  refine ⟨?_,h⟩
  rw [← total_fee,← total_fee]
  exact tally_mod h


/-- Two checks with common quartic part abcd; the lower corrections
are a² and a²b, respectively. -/
def tweak (b : Bool) : Cubic := if b then term i0 i0 i1 else term i0 i0 c
def test (b : Bool) (x : K) := (term i0 i1 i2).run x * x.vec.2.2.2 + (tweak b).run x

theorem test_degree (b : Bool) : AdditiveDegree 4 (test b) := by
  have e : Vanishes 5 (tweak b).run := by
    have t : (fun x => (tweak b).run x * (1:F) + 0) = (tweak b).run := by funext x; grind
    rw [← t]
    exact FiveWitness.affine_step (n := 4) (p := fun _ => 1) (tweak b).degree
      (by intro _ _ _ _ _ _; rfl) (fun _ => 0) (by intro _ _; rfl)
  exact FiveWitness.affine_step (n := 4) (p := fun x => x.vec.2.2.2)
    (term i0 i1 i2).degree e (fun x => x.vec.2.2.2) (by intro _ _; rfl)

theorem cubic_change : AdditiveDegree 3 (fun x => test false x - test true x) := by
  have e : (fun x => test false x - test true x) = (CSub (tweak false) (tweak true)).run := by
    funext x
    change _ = (tweak false).run x + m * (tweak true).run x
    exact (by decide : ∀ p q t : F, (p+q)-(p+t)=q+m*t)
      ((term i0 i1 i2).run x * x.vec.2.2.2) ((tweak false).run x) ((tweak true).run x)
  rw [e]
  exact Cubic.degree _

private def table (b : Bool) (v : V) : F :=
  let k := 27*v.1.val + 9*v.2.1.val + 3*v.2.2.1.val + v.2.2.2.val
  let n := if b then 89399132129750954637659915426322574224 else 316598042112706553976345666484618830612
  ⟨(n / 3^k)%3, Nat.mod_lt _ (by decide)⟩

theorem test_count (b : Bool) : missed (test b) = if b then 429 else 420 := by
  have e : coordinates (test b) = table b := by
    funext v
    exact (by decide +kernel : ∀ t : Bool, ∀ a x y d : F,
      coordinates (test t) (a,x,y,d) = table t (a,x,y,d))
      b v.1 v.2.1 v.2.2.1 v.2.2.2
  rw [missed_total,e]
  clear e
  revert b
  decide +kernel

theorem test_genuine (b : Bool) : ¬ AdditiveDegree 3 (test b) := by
  intro h
  have q := possibilities h
  rw [test_count] at q
  unfold Candidate at q
  cases b <;> simp at q

/-- Three is the largest divisor of every degree-four-or-lower
loss, even witnessed by two checks of exact degree four. -/
theorem exact_divisor (n : Nat) :
    (∀ f : K → F, AdditiveDegree 4 f → n ∣ missed f) ↔ n ∣ 3 := by
  constructor
  · intro h
    have a := h _ (test_degree false)
    have b := h _ (test_degree true)
    rw [test_count] at a b
    exact Nat.dvd_gcd (show n ∣ 420 from a) (show n ∣ 429 from b)
  · exact fun h _ hf => Nat.dvd_trans h (three_dvd hf)

/-- Nine is the largest modulus invariant under every change of
the lower cubic terms, for the actual number of unordered misses. -/
theorem exact_modulus (n : Nat) :
    (∀ f g : K → F, AdditiveDegree 4 f → AdditiveDegree 4 g →
      AdditiveDegree 3 (fun x => f x - g x) → missed f % n = missed g % n) ↔ n ∣ 9 := by
  constructor
  · intro h
    have q := h _ _ (test_degree false) (test_degree true) cubic_change
    rw [test_count,test_count] at q
    change 420%n=429%n at q
    by_cases b : n < 430
    · exact (by decide +kernel : ∀ d : Fin 430, 420%d.val=429%d.val → d.val ∣ 9) ⟨n,b⟩ q
    · rw [Nat.mod_eq_of_lt (show 420<n by omega), Nat.mod_eq_of_lt (show 429<n by omega)] at q
      contradiction
  · intro h f g hf hg hc
    have t := tally_mod (label_mod hf hg (same_bend hc))
    rw [total_fee,total_fee] at t
    rw [← Nat.mod_mod_of_dvd (missed f) h,← Nat.mod_mod_of_dvd (missed g) h,t]

end FormalResearch.Discrete.FivePolar
