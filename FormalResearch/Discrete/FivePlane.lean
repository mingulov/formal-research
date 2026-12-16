import FormalResearch.Discrete.FiveSpectrum

/-!
A two-dimensional obstruction for additive quartics. On any translate
of a ternary 3 by 3 grid the six-block responses are quadratic. The
number of unavoidable zeros of each nondegenerate binary form is
bounded below by the representative 1 or 2 of its determinant.
-/
namespace FormalResearch.Discrete.FivePlane
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum

def ray (u : K) (g : K → Nat) (x : K) := g x + g (x+u) + g (x+u+u)
def board (u v : K) (g : K → Nat) := ray u (ray v g)

theorem mass_ray (u : K) (g : K → Nat) : mass (ray u g) = 3 * mass g := by
  have t := mass_shift (fun x => g (x+u)) u
  unfold ray
  rw [mass_add,mass_add,t,mass_shift]
  omega

theorem mass_board (u v : K) (g : K → Nat) : mass (board u v g) = 9 * mass g := by
  rw [board,mass_ray,mass_ray]
  omega

private theorem mono3 {f g : F → Nat} (e : ∀ i, f i ≤ g i) : sum3 f ≤ sum3 g :=
  Nat.add_le_add (Nat.add_le_add (e z) (e o)) (e m)

theorem mass_mono {f g : K → Nat} (e : ∀ x, f x ≤ g x) : mass f ≤ mass g := by
  unfold mass allCenters
  refine mono3 fun i => mono3 fun j => mono3 fun k => mono3 fun l => ?_
  exact e _

def stripe (x d a : F) : Nat := loss x + loss (x+d) + loss (x+d+d+a)
def det (a b c : F) : F := a*c - b*b

private theorem binary_table : ∀ a b c x d e : F,
    (det a b c).val ≤ stripe x e c + stripe (x+d) (e+b) c +
      stripe (x+d+d+a) (e+b+b) c := by decide

theorem stripe_line {g : K → F} {v : K} {c : F}
    (hv : ∀ x, diff v (diff v g) x = c) (x : K) :
    ray v (fun y => loss (g y)) x = stripe (g x) (diff v g x) c := by
  have e := hv x
  unfold ray stripe diff
  unfold diff at e
  grind

theorem plane {g : K → F} {u v : K} {a b c : F}
    (hu : ∀ x, diff u (diff u g) x = a)
    (hm : ∀ x, diff u (diff v g) x = b)
    (hv : ∀ x, diff v (diff v g) x = c) (x : K) :
    (det a b c).val ≤ board u v (fun y => loss (g y)) x := by
  have step (y) : diff v g (y+u) = diff v g y + b := by
    have t := hm y
    change diff v g (y+u) - diff v g y = b at t
    grind
  have h : g (x+u) = g x + diff u g x := by unfold diff; grind
  have h' : g (x+u+u) = g x + diff u g x + diff u g x + a := by
    have t := hu x
    unfold diff at *
    grind
  rw [board,ray,stripe_line hv,stripe_line hv,stripe_line hv,step (x+u),step x,h',h]
  exact binary_table a b c (g x) (diff u g x) (diff v g x)

def col (f : K → F) (k : Key) : K → F := fun x => profile f x k.1 k.2.1 k.2.2
def bend (f : K → F) (u v : K) : Pair :=
  let p := profile (diff u (diff v f)) 0
  (p false r0 false,p false r1 false)

theorem col_diff (f : K → F) (k : Key) (u : K) :
    diff u (col f k) = col (diff u f) k := by
  funext x
  exact (delta f x u k.1 k.2.1 k.2.2).symm

theorem col_bend {f : K → F} (hf : AdditiveDegree 4 f) (k : Key) (u v x : K) :
    diff u (diff v (col f k)) x = even (bend f u v) k.1 k.2.1 k.2.2 := by
  obtain ⟨p,h⟩ := movement (f := diff v f) (hf v) u
  unfold Moves at h
  have e : bend f u v = p := by
    unfold bend
    rw [h]
    exact (by decide : ∀ i j : F,
      (even (i,j) false r0 false,even (i,j) false r1 false) = (i,j)) p.1 p.2
  rw [col_diff,col_diff,e,col,quadratic_static (f := diff u (diff v f)) (hf v u) x,h]

def four (g : Row → Nat) := g r0 + g r1 + g r2 + g r3
def layer (g : Key → Nat) (h : Bool) := four fun r => g (h,r,false) + g (h,r,true)
def tally (g : Key → Nat) := layer g false + layer g true

private theorem four_mono {f g : Row → Nat} (h : ∀ i, f i ≤ g i) : four f ≤ four g :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

theorem tally_mono {f g : Key → Nat} (h : ∀ k, f k ≤ g k) : tally f ≤ tally g :=
  Nat.add_le_add (four_mono fun _ => Nat.add_le_add (h _) (h _))
    (four_mono fun _ => Nat.add_le_add (h _) (h _))

private theorem layer_add (f g : Key → Nat) (i : Bool) :
    layer (fun k => f k + g k) i = layer f i + layer g i := by
  simp only [layer,four]
  omega

private theorem tally_add (f g : Key → Nat) :
    tally (fun k => f k + g k) = tally f + tally g := by
  simp only [tally,layer_add]
  omega

private theorem tally_ray (u x : K) (f : Key → K → Nat) :
    tally (fun k => ray u (f k) x) = ray u (fun y => tally (fun k => f k y)) x := by
  simp only [ray,tally_add]

private theorem tally_board (u v x : K) (f : Key → K → Nat) :
    tally (fun k => board u v (f k) x) = board u v (fun y => tally (fun k => f k y)) x := by
  simp only [board,tally_ray]

def charge (p q t : Pair) : Nat := tally fun k =>
  (det (even p k.1 k.2.1 k.2.2) (even q k.1 k.2.1 k.2.2)
    (even t k.1 k.2.1 k.2.2)).val

theorem local_cost {f : K → F} (hf : AdditiveDegree 4 f) (u v x : K) :
    charge (bend f u u) (bend f u v) (bend f v v) ≤ board u v (costs f) x := by
  let g (k : Key) (y : K) := loss (col f k y)
  have e : costs f = (fun y => tally (fun k => g k y)) := rfl
  rw [e,← tally_board]
  exact tally_mono fun k =>
    plane (col_bend hf k u u) (col_bend hf k u v) (col_bend hf k v v) x

theorem plane_bound {f : K → F} (hf : AdditiveDegree 4 f) (u v : K) :
    9 * charge (bend f u u) (bend f u v) (bend f v v) ≤ missed f := by
  have b := mass_mono (local_cost hf u v)
  rw [mass_const,mass_board,mass_cost] at b
  omega

def nilPair : Pair := (z,z)
def ratio (p q : Pair) : F := if q=nilPair then z else if q=p then o else m

/-- If the determinant pencil is nonzero, its four projective values
have sum at least three. Each is repeated at four labels. -/
theorem projective (p q t : Pair) (small : charge p q t < 12) :
    q = pMul (ratio p q) p ∧ (p ≠ nilPair → t = pMul (ratio p q * ratio p q) p) := by
  have test : ∀ a b i j s w : F, charge (a,b) (i,j) (s,w) < 12 →
      (i,j) = pMul (ratio (a,b) (i,j)) (a,b) ∧
      ((a,b) ≠ nilPair → (s,w) =
        pMul (ratio (a,b) (i,j) * ratio (a,b) (i,j)) (a,b)) := by decide
  exact test p.1 p.2 q.1 q.2 t.1 t.2 small

private theorem peel (f : K → F) (u v : K) :
    bend f u v =
    (diff u (diff v (col f (false,r0,false))) 0,
     diff u (diff v (col f (false,r1,false))) 0) := by
  simp only [col_diff]
  rfl

theorem bend_swap (f : K → F) (u v : K) : bend f u v = bend f v u := by
  have e : diff u (diff v f) = diff v (diff u f) := by
    funext x
    unfold diff
    rw [show x+u+v = x+v+u by grind]
    exact (by decide : ∀ a b c d : F, a-b-(c-d)=a-c-(b-d)) _ _ _ _
  unfold bend
  rw [e]

theorem bend_add {f : K → F} (hf : AdditiveDegree 4 f) (u v w : K) :
    bend f (u+v) w = pAdd (bend f u w) (bend f v w) := by
  have e (k : Key) : diff (u+v) (diff w (col f k)) 0 =
      diff u (diff w (col f k)) 0 + diff v (diff w (col f k)) 0 := by
    have j := (col_bend hf k v w u).trans (col_bend hf k v w 0).symm
    generalize diff w (col f k) = g at *
    have za (x : K) : 0+x=x := by grind
    simp only [diff,za] at j ⊢
    exact (by decide : ∀ a b c d : F, a-b=c-d → a-d=(b-d)+(c-d)) _ _ _ _ j
  rw [peel,peel f u,peel f v]
  exact Prod.ext (e _) (e _)

theorem bend_add' {f : K → F} (hf : AdditiveDegree 4 f) (u v w : K) :
    bend f u (v+w) = pAdd (bend f u v) (bend f u w) := by
  rw [bend_swap, bend_add hf,bend_swap f v,bend_swap f w]

theorem small_grid {f : K → F} (hf : AdditiveDegree 4 f) (small : missed f < 108)
    (u v : K) : charge (bend f u u) (bend f u v) (bend f v v) < 12 := by
  have e := plane_bound hf u v
  omega

private theorem scalar_add (p : Pair) (h : p ≠ nilPair) (x y w : F)
    (e : pMul w p = pAdd (pMul x p) (pMul y p)) : w = x+y :=
  (by decide : ∀ a b x y w : F, (a,b) ≠ nilPair →
    pMul w (a,b) = pAdd (pMul x (a,b)) (pMul y (a,b)) → w = x+y)
    p.1 p.2 x y w h e

private theorem polarization (p q : Pair) (x y : F)
    (e : pAdd (pAdd (pMul (x*x) p) q) (pAdd q (pMul (y*y) p)) =
         pMul ((x+y)*(x+y)) p) : q = pMul (x*y) p := by
  simp only [pAdd,pMul,Prod.mk.injEq] at e
  have table : ∀ a b x y : F, x*x*a + b + (b+y*y*a) = (x+y)*(x+y)*a →
      b = x*y*a := by decide
  exact Prod.ext (table _ _ _ _ e.1) (table _ _ _ _ e.2)

/-- Any nonzero second response below 108 must factor through one
ternary linear functional, with a common square on both axes. -/
theorem rank_one_or_zero {f : K → F} (hf : AdditiveDegree 4 f)
    (small : missed f < 108) :
    (∀ u v, bend f u v = nilPair) ∨
    (∃ p : Pair, ∃ d : K → F, p ≠ nilPair ∧ (∃ x, d x = o) ∧
      (∀ u v, d (u+v) = d u + d v) ∧
      ∀ u v, bend f u v = pMul (d u * d v) p) := by
  by_cases zero : ∀ u, bend f u u = nilPair
  · left
    intro u v
    have e := (projective _ _ _ (small_grid hf small u v)).1
    rw [zero u] at e
    exact e.trans ((by decide : ∀ x : F, pMul x nilPair = nilPair) _)
  right
  obtain ⟨s,hs⟩ := Classical.not_forall.mp zero
  let p := bend f s s
  let d := fun x => ratio p (bend f s x)
  have lin (x : K) : bend f s x = pMul (d x) p :=
    (projective _ _ _ (small_grid hf small s x)).1
  have diag (x : K) : bend f x x = pMul (d x*d x) p :=
    (projective _ _ _ (small_grid hf small s x)).2 hs
  have add (u v : K) : d (u+v) = d u + d v := by
    apply scalar_add p hs
    rw [← lin,← lin,← lin,bend_add' hf]
  refine ⟨p,d,hs,⟨s,?_⟩,add,?_⟩
  · unfold d ratio p
    rw [if_neg hs,if_pos rfl]
  intro u v
  have t := diag (u+v)
  rw [bend_add hf,bend_add' hf,bend_add' hf,diag u,diag v,bend_swap f v u,add] at t
  exact polarization p _ _ _ t

private theorem saturated {w : Word} (full : score w = 16) : ∀ a r s, w a r s = z := by
  have axis (v : Row → Bool → F) : axisLoss v ≤ 8 ∧
      (axisLoss v = 8 → ∀ r s, v r s = z) := by
    have row (r : Row) : rowLoss v r ≤ 2 ∧
        (rowLoss v r = 2 → ∀ s, v r s = z) := by
      have b : ∀ x y : F, loss x + loss y ≤ 2 ∧
          (loss x + loss y = 2 → x=z ∧ y=z) := by decide
      have t := b (v r false) (v r true)
      refine ⟨t.1,?_⟩
      intro q s
      cases s
      · exact (t.2 q).1
      · exact (t.2 q).2
    have a := (row r0).1
    have b := (row r1).1
    have c := (row r2).1
    have d := (row r3).1
    unfold axisLoss
    refine ⟨by omega,?_⟩
    intro eq r
    have hi : ∀ j : Row, j=r0 ∨ j=r1 ∨ j=r2 ∨ j=r3 := by decide
    rcases hi r with rfl|rfl|rfl|rfl <;> apply (row _).2 <;> omega
  have a := (axis (w false)).1
  have b := (axis (w true)).1
  unfold score at full
  intro j
  cases j
  · exact (axis _).2 (by omega)
  · exact (axis _).2 (by omega)

theorem straight {f : K → F} (hf : AdditiveDegree 4 f)
    (h0 : ∀ u v, bend f u v = nilPair)
    (u : K) (k : Key) (x : K) :
    col f k (x+u) = col f k x + col (diff u f) k 0 := by
  have b := col_bend hf k x u 0
  rw [h0 x u] at b
  have zero : ∀ a r s, even nilPair a r s = z := by decide
  rw [zero,col_diff f] at b
  unfold diff at b
  rw [show (0:K)+x=x by grind] at b
  have d := congrFun (col_diff f k u) x
  unfold diff at d
  exact (by decide : ∀ w y t s : F, w-y=t → t-s=z → w=y+s) _ _ _ _ d b

theorem line_bound {f : K → F} (hf : AdditiveDegree 4 f)
    (h0 : ∀ u v, bend f u v = nilPair) (u : K) :
    81 * 16 ≤ 3 * missed f + 81 * score (profile (diff u f) 0) := by
  let g (k : Key) (y : K) := loss (col f k y)
  have e (x : K) (k : Key) :
      1 ≤ ray u (g k) x + loss (col (diff u f) k 0) := by
    unfold ray g
    rw [straight hf h0 u k (x+u),straight hf h0 u k x]
    exact (by decide : ∀ a b : F, 1 ≤ loss a + loss (a+b) + loss (a+b+b) + loss b) _ _
  have t (x : K) : 16 ≤ ray u (costs f) x + score (profile (diff u f) 0) := by
    have w := tally_mono (e x)
    rw [tally_add,tally_ray] at w
    exact w
  have m := mass_mono t
  rw [mass_const,mass_add,mass_ray,mass_cost,mass_const] at m
  exact m

theorem small_flat {f : K → F} (hf : AdditiveDegree 4 f) (small : missed f < 162)
    (h0 : ∀ u v, bend f u v = nilPair) : constantResponse f := by
  intro v
  have b := line_bound hf h0 v
  obtain ⟨p,hp⟩ := profile_fits (f := diff v f) (hf v)
  have e : profile (diff v f) 0 = cell true p :=
    funext fun i => funext fun r => funext fun s => hp i r s
  have k := static_cost p
  rw [← e] at k
  unfold StaticCost at k
  have t := saturated (w := profile (diff v f) 0) (by omega)
  funext a r s
  have w := straight hf h0 v (a,r,s) 0
  rw [show (0:K)+v=v by grind] at w
  unfold col at w
  rw [t] at w
  exact w.trans ((by decide : ∀ y : F, y+z=y) _)


end FormalResearch.Discrete.FivePlane
