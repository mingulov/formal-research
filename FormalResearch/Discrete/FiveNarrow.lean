import FormalResearch.Discrete.FiveIntersection

/-!
A small aperiodic configuration, if it exists, must concentrate its
motions on one axis. Both forms on the other axis are rank-one
squares up to sign and both odd slopes vanish identically there.
-/
namespace FormalResearch.Discrete.FiveNarrow
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection

theorem mass_ext {b c : K → Nat} (le : ∀ u, b u ≤ c u) (e : mass b = mass c) :
    ∀ u, b u = c u := by
  intro u
  apply Classical.byContradiction
  intro ne
  have t (v : K) : b v + flag (fun x => x=u) v ≤ c v := by
    by_cases h : v=u
    · subst v
      have a := le u
      simp [flag]
      omega
    · simpa [flag,h] using le v
  have h := mass_mono t
  rw [mass_add] at h
  change mass b + vol (fun x => x=u) ≤ mass c at h
  rw [singleton] at h
  omega

theorem always_six {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) {u : K}
    (p : core f u) (n : u≠0) : tally (pulse f u)=6 := by
  obtain ⟨v,w,_⟩ := only_plane hf r small
  have a := active_count hf
  rw [v,w] at a
  have q : mass (fun x => 6 * flag (core f) x) =
      mass (fun x => tally (FiveIntersection.hit f x) + 6 * flag (fun y => y=0) x) := by
    rw [mass_scale,mass_add,mass_scale]
    change 6 * vol (core f) = mass (fun x => tally (FiveIntersection.hit f x)) + 6 * vol (fun y => y=0)
    rw [v,singleton]
    omega
  have t := mass_ext (each_weight hf r) q u
  have e : FiveIntersection.hit f u = pulse f u := by
    funext k
    simp [FiveIntersection.hit,flag,p]
  simpa [e,flag,p,n] using t.symm

theorem layer_mono {b c : Key → Nat} {h : Bool}
    (le : ∀ r s, b (h,r,s) ≤ c (h,r,s)) : layer b h ≤ layer c h := by
  dsimp only [layer,four]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le _ _) (le _ _))
    (Nat.add_le_add (le _ _) (le _ _))) (Nat.add_le_add (le _ _) (le _ _)))
    (Nat.add_le_add (le _ _) (le _ _))

theorem layer_le (b : Key → Nat) (h : Bool) (i : Row) (s : Bool) :
    b (h,i,s) ≤ layer b h := by
  dsimp only [layer,four]
  rcases (by decide : ∀ i : Row, i=r0 ∨ i=r1 ∨ i=r2 ∨ i=r3) i with
    rfl|rfl|rfl|rfl <;> cases s <;> omega

theorem layer_zero {b : Key → Nat} {h : Bool}
    (t : ∀ i s, b (h,i,s) = 0) : layer b h = 0 := by
  simp [layer,four,t]

theorem layer_scale (n : Nat) (b : Key → Nat) (h : Bool) :
    layer (fun k => n * b k) h = n * layer b h := by
  simp only [layer,four,Nat.mul_add]

theorem layers (b : Key → Nat) (h : Bool) : layer b h + layer b (!h) = tally b := by
  cases h
  · rfl
  · exact Nat.add_comm _ _

theorem pulse_le {f : K → F} {u : K} (p : core f u) (k : Key) :
    pulse f u k ≤ movingBit f k := by
  by_cases e : pulse f u k = 0
  · exact e.symm ▸ Nat.zero_le _
  have t : active f k := ⟨u,p,e⟩
  rw [movingBit,if_pos t]
  exact (by decide : ∀ x : F, bit x ≤ 1) _

theorem filled {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) {h : Bool} {i : Row} {s : Bool}
    (a : active f (h,i,s)) : 6 ≤ layer (movingBit f) h := by
  obtain ⟨u,p,e⟩ := a
  have n : u ≠ 0 := by
    intro eq
    subst u
    apply e
    change bit (col f (h,i,s) (0+0) - col f (h,i,s) 0) = 0
    rw [show (0:K)+0=0 by grind]
    exact (by decide : ∀ a : F, bit (a-a)=0) _
  have six := always_six hf r small p n
  obtain ⟨c,t⟩ := pulse_shape hf u
  have y := (min_weight c).2
  rw [← t] at y
  obtain ⟨b,hb⟩ := y six
  have nb : b ≠ h := by
    intro eq
    subst b
    exact e (hb i s)
  have bb : b = !h := (by decide : ∀ x y : Bool, x≠y → x = !y) b h nb
  rw [bb] at hb
  rw [← layers _ h,layer_zero hb,Nat.add_zero] at six
  exact Nat.le_trans (Nat.le_of_eq six.symm)
    (layer_mono (fun i s => pulse_le p (h,i,s)))

theorem silent_axis {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) : ∃ h : Bool, layer (fee f) h < 18 := by
  obtain ⟨_,e,_⟩ := only_plane hf r small
  have t : ∃ h : Bool, layer (movingBit f) h < 6 := by
    unfold tally at e
    by_cases a : layer (movingBit f) false < 6
    · exact ⟨false,a⟩
    · exact ⟨true,by omega⟩
  obtain ⟨h,w⟩ := t
  have zc (i : Row) (s : Bool) : movingBit f (h,i,s) = 0 := by
    have ne : ¬ active f (h,i,s) := fun a => Nat.not_le_of_gt w (filled hf r small a)
    simp [movingBit,ne]
  have q : layer (fun k => 27 * movingBit f k) (!h) ≤ layer (fee f) (!h) :=
    layer_mono (fun i s => moving_bound hf (!h,i,s))
  rw [← layers _ h,layer_zero zc,Nat.zero_add] at e
  rw [layer_scale,e] at q
  rw [← total_fee,← layers _ h] at small
  exact ⟨h,by omega⟩

def group (h b : Bool) : Row := if h then (if b then r3 else r2) else if b then r1 else r0

theorem distinct (h : Bool) : group h false ≠ group h true := by cases h <;> decide

theorem dir_layer (c : Row → Nat) (h : Bool) :
    layer (fun k => c (direction k)) h = 4 * (c (group h false) + c (group h true)) := by
  cases h
  · change c r0+c r0+(c r1+c r1)+(c r0+c r0)+(c r1+c r1)=4*(c r0+c r1)
    omega
  · change c r2+c r2+(c r3+c r3)+(c r2+c r2)+(c r3+c r3)=4*(c r2+c r3)
    omega

theorem hyperplanes {f : K → F} (hf : AdditiveDegree 4 f)
    (c : vol (core f) = 9) {h : Bool} (w : layer (fee f) h < 18) :
    ∀ b, vol (part f (group h b)) = 27 := by
  have e : layer (fun k => cost f (direction k)) h ≤ layer (fee f) h :=
    layer_mono fun i s => column_bound hf (h,i,s)
  rw [dir_layer] at e
  have a (b : Bool) : 27 ≤ vol (part f (group h b)) := by
    have d := dimensions (part_subspace f (group h b))
    have t : cost f (group h b) < 9 := by cases b <;> omega
    unfold cost tariff at t
    split at t
    · omega
    split at t
    · omega
    split at t <;> omega
  have t := (maximal_pair hf (distinct h)).1
  rw [c] at t
  have x := Nat.mul_le_mul_left (vol (part f (group h false))) (a true)
  have y := Nat.mul_le_mul_right (vol (part f (group h true))) (a false)
  have u := a true
  have v := a false
  intro b
  cases b <;> omega


def odd (f : K → F) (h : Bool) (u : K) (i : Row) : F :=
  diff u (col f (h,i,true)) 0 - diff u (col f (h,i,false)) 0

theorem odd_add {f : K → F} (hf : AdditiveDegree 4 f)
    (h : Bool) (u v : K) (i : Row) : odd f h (u+v) i = odd f h u i + odd f h v i := by
  have e := col_bend hf (h,i,true) u v 0
  have t := col_bend hf (h,i,false) u v 0
  have w (p : Pair) : even p h i true = even p h i false := rfl
  change diff u (diff v (col f (h,i,true))) 0 = even (bend f u v) h i true at e
  change diff u (diff v (col f (h,i,false))) 0 = even (bend f u v) h i false at t
  have d := (e.trans (w _)).trans t.symm
  unfold odd diff at *
  rw [show (0:K)+(u+v)=0+u+v by grind]
  grind

theorem quiet_odd {f : K → F} (hf : AdditiveDegree 4 f)
    {h : Bool} (w : layer (fee f) h < 18) {u : K} {b : Bool}
    (p : part f (group h b) u) (i : Row) : odd f h u i = z := by
  obtain ⟨q,t⟩ := profile_fits (f := diff u f) (hf u)
  let y := if h then q.2.2 else q.2.1
  have cell_eq (j : Row) (s : Bool) :
      diff u (col f (h,j,s)) 0 =
      evenRow (evenPart q.1 h) j + signedTerm true s (oddRow y j) := by
    rw [col_diff]
    exact t _ _ _
  have zero_on (j : Row) (a : direction (h,j,false) = group h b) : oddRow y j = z := by
    have s (x : Bool) : diff u (col f (h,j,x)) 0 = z := by
      have v : Radical (col f (h,j,x)) u := by
        rw [part_radical hf,show direction (h,j,x)=direction (h,j,false) from rfl,a]
        exact p
      have ne : ¬ Balanced (col f (h,j,x)) := by
        intro g
        have l := layer_le (fee f) h j x
        have o : fee f (h,j,x) = 27 := g z
        omega
      exact regular ne v
    have e := s false
    have r := s true
    rw [cell_eq] at e r
    exact (by decide : ∀ p t : F, p + signedTerm true false t = z →
      p + signedTerm true true t = z → t = z) _ _ e r
  have zc : y = (z,z) := by
    cases b
    · have a := zero_on r0 (by cases h <;> rfl)
      have d := zero_on r2 (by cases h <;> rfl)
      exact (by decide : ∀ x y : F, oddRow (x,y) r0=z → oddRow (x,y) r2=z →
        (x,y)=(z,z)) y.1 y.2 a d
    · have a := zero_on r1 (by cases h <;> rfl)
      have d := zero_on r3 (by cases h <;> rfl)
      exact (by decide : ∀ x y : F, oddRow (x,y) r1=z → oddRow (x,y) r3=z →
        (x,y)=(z,z)) y.1 y.2 a d
  rw [odd,cell_eq,cell_eq,zc]
  exact (by decide : ∀ d : F, ∀ i : Row, d + signedTerm true true (oddRow (z,z) i) -
    (d + signedTerm true false (oddRow (z,z) i)) = z) _ _

theorem vanishing {f : K → F} (hf : AdditiveDegree 4 f)
    (c : vol (core f) = 9) {h : Bool} (w : layer (fee f) h < 18) :
    ∀ u i, odd f h u i = z := by
  have t := hyperplanes hf c w
  have e := (incidence (part_subspace f _) (part_subspace f _) (inter hf (distinct h))).2
  rw [t,t,c] at e
  intro u i
  obtain ⟨x,p,q⟩ := e (by decide) u
  have a := odd_add hf h x (u-x) i
  rw [show x+(u-x)=u by grind,quiet_odd hf w p,quiet_odd hf w q] at a
  exact a.trans (by decide)

def form (f : K → F) (i : Row) (u v : K) := atDir (bend f u v) i

theorem form_swap (f : K → F) (i : Row) (u v : K) :
    form f i u v = form f i v u := by rw [form,bend_swap]; rfl

theorem form_add {f : K → F} (hf : AdditiveDegree 4 f) (i : Row) (u v w : K) :
    form f i (u+v) w = form f i u w + form f i v w := by
  unfold form
  rw [bend_add hf]
  exact (by decide : ∀ x y v w : F, ∀ i : Row, atDir (pAdd (x,y) (v,w)) i =
    atDir (x,y) i + atDir (v,w) i) _ _ _ _ _

theorem member {f : K → F} (hf : AdditiveDegree 4 f) (i : Row) (u : K) :
    part f i u ↔ ∀ v, form f i u v = z := by
  have e : (fun v => form f i u v) = fun v => atDir (bend f v u) i :=
    funext fun v => form_swap f i u v
  rw [part_iff hf]
  exact Iff.symm (by simp only [← congrFun e])

theorem volume_eq {P Q : K → Prop} (le : ∀ x, P x → Q x) (e : vol P = vol Q) :
    ∀ x, Q x → P x := by
  have t (x : K) : flag P x ≤ flag Q x := by
    by_cases p : P x
    · simp [flag,p,le x p]
    · simp [flag,p]
  intro x q
  have a := mass_ext t e x
  apply Classical.byContradiction
  intro b
  simp [flag,q,b] at a

theorem entire {P : K → Prop} (t : ∀ x, P x) : vol P = 81 := by
  have a : flag P = fun _ => 1 := by funext u; simp [flag,t u]
  rw [vol,a,mass_const]

theorem level {d : K → F} (a : ∀ u v, d (u+v) = d u + d v) {w : K} (n : d w ≠ z) :
    vol (fun u => d u = z) = 27 := by
  let g (u : K) := flag (fun v => d v = z) u
  have e : ray w g = fun _ => 1 := by
    funext u
    have h (x : K) : g x = loss (d x) := by
      by_cases t : d x = z <;> simp [g,flag,loss,t]
    rw [ray,h,h,h,a (u+w) w,a u w]
    exact (by decide : ∀ b c : F, c ≠ z → loss b + loss (b+c) + loss (b+c+c) = 1) _ _ n
  have t := mass_ray w g
  rw [e,mass_const] at t
  change mass g = 27
  omega


private def stretch (x : F) (e : K) := if x=z then 0 else if x=o then e else e+e

theorem basis_full {P : K → Prop} (h : Subspace P) (p : ∀ i, P (basis i)) : vol P = 81 := by
  have t (i : Row) (a : F) : P (stretch a (basis i)) := by
    unfold stretch
    split
    · exact h.origin
    split
    · exact p i
    · exact h.add (p i) (p i)
  apply entire
  intro v
  have e : stretch v.vec.1 (basis r0) + stretch v.vec.2.1 (basis r1) +
      stretch v.vec.2.2.1 (basis r2) + stretch v.vec.2.2.2 (basis r3) = v :=
    (by decide : ∀ a b c d : F, stretch a (basis r0) + stretch b (basis r1) +
      stretch c (basis r2) + stretch d (basis r3) = ⟨(a,b,c,d)⟩)
      v.vec.1 v.vec.2.1 v.vec.2.2.1 v.vec.2.2.2
  rw [← e]
  exact h.add (h.add (h.add (t _ _) (t _ _)) (t _ _)) (t _ _)

def Square (f : K → F) (i : Row) : Prop :=
  ∃ (a : F) (d : Row → F), a≠z ∧ (∃ j, d j≠z) ∧
    ∀ j l, form f i (basis j) (basis l) = a * d j * d l

theorem square {f : K → F} (hf : AdditiveDegree 4 f)
    {i : Row} (h : vol (part f i) = 27) : Square f i := by
  have t : ∃ j : Row, ¬ part f i (basis j) := by
    apply Classical.byContradiction
    intro bad
    have e := basis_full (part_subspace f i) fun j =>
      Classical.byContradiction fun n => bad ⟨j,n⟩
    omega
  obtain ⟨j,q⟩ := t
  let e := basis j
  let d (x : K) := form f i x e
  have add (x y : K) : d (x+y) = d x + d y := form_add hf _ _ _ _
  have l : ∃ w, d w ≠ z :=
    Classical.byContradiction (fun bad => q ((part_iff hf _ _).mpr fun v =>
      Classical.byContradiction (fun n => bad ⟨v,n⟩)))
  obtain ⟨w,n⟩ := l
  have ker (x : K) (a : d x = z) : part f i x :=
    volume_eq (P := part f i) (Q := fun v => d v = z)
      (fun v r => (member hf i v).mp r e) (h.trans (level add n).symm) x a
  have ne : d e ≠ z := fun v => q (ker e v)
  refine ⟨d e,fun r => d (basis r),ne,⟨j,ne⟩,?_⟩
  have fac (x y : K) : form f i x y = d e * d x * d y := by
    rcases (by decide : ∀ a b : F, b≠z → a=z ∨ a=b ∨ a+b=z) (d x) (d e) ne with
      v|v|v
    · rw [(member hf i x).mp (ker x v) y,v]
      exact (by decide : ∀ a b : F, z=a*z*b) _ _
    · have d0 : d (x-e) = z := by
        have b := add (x-e) e
        rw [show x-e+e=x by grind,v] at b
        grind
      have z0 := (member hf i _).mp (ker _ d0) y
      have r := form_add hf i (x-e) e y
      rw [show x-e+e=x by grind,z0,form_swap f i e] at r
      change form f i x y = z + d y at r
      rw [r,v]
      exact (by decide : ∀ a b : F, a≠z → z+b=a*a*b) _ _ ne
    · have z0 := (member hf i _).mp (ker (x+e) ((add x e).trans v)) y
      rw [form_add hf,form_swap f i e] at z0
      exact (by decide : ∀ a b x y : F, a≠z → b+a=z → x+y=z → x=a*b*y)
        (d e) (d x) _ (d y) ne v z0
  exact fun j l => fac _ _

theorem obstruction {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f < 234) :
    ∃ h, (∀ b, Square f (group h b)) ∧ (∀ u i, odd f h u i = z) := by
  obtain ⟨h,w⟩ := silent_axis hf r small
  have c := (only_plane hf r small).1
  exact ⟨h,fun b => square hf (hyperplanes hf c w b),vanishing hf c w⟩

end FormalResearch.Discrete.FiveNarrow
