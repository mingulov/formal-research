import FormalResearch.Discrete.FiveReturns

/-!
The bijection between six-element return sets and cyclic labels.
Unordered equality means permutation of the six entries, never equality
of a chosen tuple ordering.
-/
namespace FormalResearch.Discrete.FiveBlocks
open FiveCycle FiveField FiveReturns

def base (u : K) : Six :=
  ⟨0,u,spin u,spin (spin u),spin (spin (spin u)),spin (spin (spin (spin u)))⟩

def block (v u : K) : Six :=
  ⟨v+0,v+u,v+spin u,v+spin (spin u),
    v+spin (spin (spin u)),v+spin (spin (spin (spin u)))⟩

private def scale (s : Six) (u : K) : Six :=
  ⟨s.a*u,s.b*u,s.c*u,s.d*u,s.e*u,s.f*u⟩

private theorem scale_base (u : K) : scale (base 1) u = base u := by
  simp only [scale, base, ← spin_mul, Lean.Grind.Semiring.one_mul,
    Lean.Grind.Semiring.zero_mul]

private theorem scale_aux (s : Six) (u : K) :
    (scale s u).p 1 = s.p 1*u ∧ (scale s u).p 2 = s.p 2*u^2 ∧
    (scale s u).p 4 = s.p 4*u^4 ∧ (scale s u).e₃ = s.e₃*u^3 := by
  unfold Six.p Six.sum Six.e₃ scale
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

private theorem unit : Return (base 1) ∧ (base 1).e₃ = 0 := by
  unfold Return Six.prefixZero
  decide

theorem base_return {u : K} (hu : u ≠ 0) : Return (base u) ∧ (base u).e₃ = 0 := by
  have map : (scale (base 1) u).items = (base 1).items.map (fun x => x*u) := rfl
  have hd := nodup_map unit.1.1 (fun x => x*u) (by
    intro x y h
    exact cancel hu (by grind))
  rw [← scale_base u]
  obtain ⟨a,b,c',d⟩ := scale_aux (base 1) u
  refine ⟨⟨map.symm ▸ hd, ?_⟩, ?_⟩
  · unfold Six.prefixZero
    rw [a,b,c',unit.1.2.1,unit.1.2.2.1,unit.1.2.2.2]
    grind
  · rw [d,unit.2,Lean.Grind.Semiring.zero_mul]

theorem block_return (v : K) {u : K} (hu : u ≠ 0) : Return (block v u) := by
  have tr : block v u = (base u).shift (-v) := by
    have e (x : K) : x- -v = v+x := by grind
    simp only [block, base, Six.shift, e]
  rw [tr]
  exact shift_return (base_return hu).1 (-v)

theorem block_form (v : K) {u : K} (hu : u ≠ 0) (t : K) :
    (block v u).poly t = form v (u^5) t := by
  obtain ⟨ret,e⟩ := base_return hu
  obtain ⟨B,_,at_zero⟩ := centered_polynomial ret e
  have r := (root (base u) u).mpr (by simp [Six.items, base])
  rw [at_zero] at r
  have eq : u^5 = B := cancel hu (by grind)
  have tr : (block v u).shift v = base u := by
    have f (x : K) : v+x-v = x := by grind
    simp only [Six.shift, block, base, f]
  rw [← shift_poly (block v u) v t, tr, at_zero, eq]
  rfl

private theorem fold_eq {α β : Type} {l m : List α} (perm : l.Perm m)
    (step : α → β → β) (start : β)
    (swap : ∀ x y t, step x (step y t) = step y (step x t)) :
    l.foldr step start = m.foldr step start := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => exact swap _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem poly_perm {s t : Six} (h : s.items.Perm t.items) (x : K) :
    s.poly x = t.poly x := by
  have e (w : Six) : w.poly x = w.items.foldr (fun a r => (x-a)*r) 1 := by
    simp only [Six.poly, Six.items, List.foldr_cons, List.foldr_nil]
    grind
  rw [e,e]
  exact fold_eq h _ _ (by intros; grind)

theorem moments_perm {s t : Six} (h : s.items.Perm t.items) (n : Nat) :
    s.p n = t.p n := by
  have e (w : Six) : w.p n = w.items.foldr (fun a r => a^n+r) 0 := by
    simp only [Six.p, Six.sum, Six.items, List.foldr_cons, List.foldr_nil]
    grind
  rw [e,e]
  exact fold_eq h _ _ (by intros; grind)

theorem return_perm {s t : Six} (h : s.items.Perm t.items) (r : Return s) :
    Return t := by
  refine ⟨h.nodup r.1, ?_⟩
  unfold Six.prefixZero
  rw [← moments_perm h, ← moments_perm h, ← moments_perm h]
  exact r.2

def output (f : Check) (s : Six) : F :=
  f s.a.vec + f s.b.vec + f s.c.vec + f s.d.vec + f s.e.vec + f s.f.vec

theorem output_perm {s t : Six} (h : s.items.Perm t.items) (f : Check) :
    output f s = output f t := by
  have e (w : Six) : output f w = w.items.foldr (fun a r => f a.vec+r) 0 := by
    simp only [output, Six.items, List.foldr_cons, List.foldr_nil]
    grind
  rw [e,e]
  exact fold_eq h _ _ (by intros; grind)

abbrev Key := Bool × Row × Bool
abbrev Label := V × Key
def dir (k : Key) : K := ⟨point k.1 k.2.1 k.2.2⟩
def listing (l : Label) : Six := block ⟨l.1⟩ (dir l.2)

theorem dir_ne (k : Key) : dir k ≠ 0 :=
  fun h => (labels k.1 k.2.1 k.2.2).1 (congrArg K.vec h)

theorem tag_dir (k : Key) : tag (dir k).vec = k :=
  (labels k.1 k.2.1 k.2.2).2.1

private theorem dir_hit (k : Key) : hit (dir k).vec := by
  unfold hit
  rw [tag_dir]
  rfl

theorem key_unique {k j : Key} (e : (dir k)^5 = (dir j)^5) : k = j := by
  have h := (orbit (dir_ne j)).mp e
  have all : ¬hit (spin (dir j)).vec ∧ ¬hit (spin (spin (dir j))).vec ∧
      ¬hit (spin (spin (spin (dir j)))).vec ∧
      ¬hit (spin (spin (spin (spin (dir j))))).vec :=
    (labels j.1 j.2.1 j.2.2).2.2
  obtain ⟨a,b,d,g⟩ := all
  simp only [full, List.mem_cons, List.not_mem_nil, or_false] at h
  have p := dir_hit k
  rcases h with r|r|r|r|r
  · have t := tag_dir k
    rw [r, tag_dir j] at t
    exact t.symm
  · rw [r] at p; exact (a p).elim
  · rw [r] at p; exact (b p).elim
  · rw [r] at p; exact (d p).elim
  · rw [r] at p; exact (g p).elim

theorem key_exists {u : K} (hu : u ≠ 0) : ∃ k : Key, u^5 = (dir k)^5 := by
  have rep (x : K) (h : hit x.vec) : ∃ k : Key, x^5 = (dir k)^5 :=
    ⟨tag x.vec, congrArg (fun y : K => y^5) (congrArg K.mk h)⟩
  have step (x : K) (h : ∃ k : Key, (spin x)^5 = (dir k)^5) :
      ∃ k : Key, x^5 = (dir k)^5 := by
    rw [fifth_spin] at h
    exact h
  rcases coverage u.vec with h|h|h|h|h|h
  · exact (hu (congrArg K.mk h)).elim
  · exact rep u h
  · exact step u (rep _ h)
  · exact step u (step _ (rep _ h))
  · exact step u (step _ (step _ (rep _ h)))
  · exact step u (step _ (step _ (step _ (rep _ h))))

theorem valid (l : Label) : Return (listing l) :=
  block_return _ (dir_ne l.2)

theorem unique {l m : Label} (h : (listing l).items.Perm (listing m).items) :
    l = m := by
  have e (t : K) : form ⟨l.1⟩ ((dir l.2)^5) t = form ⟨m.1⟩ ((dir m.2)^5) t := by
    rw [← block_form _ (dir_ne l.2), ← block_form _ (dir_ne m.2)]
    exact poly_perm h t
  obtain ⟨i,j⟩ := form_unique e
  exact Prod.ext (congrArg K.vec i) (key_unique j)

theorem exhaust {s : Six} (h : Return s) :
    ∃ l : Label, s.items.Perm (listing l).items := by
  obtain ⟨u,hu,poly⟩ := normal_form h
  obtain ⟨k,eq⟩ := key_exists hu
  let l : Label := ((center s).vec,k)
  refine ⟨l,(List.perm_ext_iff_of_nodup h.1 (valid l).1).mpr ?_⟩
  intro x
  rw [← root, ← root, poly, eq]
  exact iff_of_eq (congrArg (fun z : K => z = 0) (block_form (center s) (dir_ne k) x).symm)

theorem bijection (s : Six) :
    Return s ↔ ∃ l : Label, s.items.Perm (listing l).items ∧
      ∀ j : Label, s.items.Perm (listing j).items → j = l := by
  constructor
  · intro r
    obtain ⟨l,p⟩ := exhaust r
    exact ⟨l,p,fun j q => unique (q.symm.trans p)⟩
  · rintro ⟨l,p,_⟩
    exact return_perm p.symm (valid l)

private def cart {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap (fun a => ys.map (fun b => (a,b)))

private theorem cart_mem {α β : Type} {xs : List α} {ys : List β}
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ cart xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem cart_size {α β : Type} (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  unfold cart
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem cart_nd {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  unfold cart
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih nd,?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hy.imp (fun h e => h (congrArg Prod.snd e))
    · intro x h y j e
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨a',ha',m⟩ := List.mem_flatMap.mp j
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp m
      have ea : a = a' := congrArg Prod.fst e
      exact ne (ea.symm ▸ ha')

private def tern : List F := [z,o,m]
private def signs := [false,true]
private def rows := [r0,r1,r2,r3]
private def allKeys := cart signs (cart rows signs)
private def centers := cart tern (cart tern (cart tern tern))
private def index := cart centers allKeys

private theorem index_all (l : Label) : l ∈ index := by
  have p : ∀ x : F, x ∈ tern := by decide
  have b : ∀ x : Bool, x ∈ signs := by decide
  have u : ∀ x : Row, x ∈ rows := by decide
  exact cart_mem
    (cart_mem (p _) (cart_mem (p _) (cart_mem (p _) (p _))))
    (cart_mem (b _) (cart_mem (u _) (b _)))

private theorem index_nd : index.Nodup := by
  have p : tern.Nodup := by decide
  have b : signs.Nodup := by decide
  have u : rows.Nodup := by decide
  exact cart_nd (cart_nd p (cart_nd p (cart_nd p p))) (cart_nd b (cart_nd u b))

def enumeration : List Six := index.map listing

theorem length : enumeration.length = 1296 := by
  simp only [enumeration, List.length_map, index, centers, allKeys, cart_size]
  decide

theorem distinct : enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) := by
  rw [enumeration, List.pairwise_map]
  exact index_nd.imp (fun h e => h (unique e))

theorem complete (s : Six) :
    Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items := by
  constructor
  · intro hs
    obtain ⟨l,p⟩ := exhaust hs
    exact ⟨listing l, List.mem_map.mpr ⟨l,index_all l,rfl⟩,p⟩
  · rintro ⟨t,ht,p⟩
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
    exact return_perm p.symm (valid l)

private def weight {α : Type} (xs : List α) (w : α → Nat) :=
  (xs.map w).sum

private theorem weight_cart {α β : Type} (xs : List α) (ys : List β) (w : α × β → Nat) :
    weight (cart xs ys) w = weight xs (fun x => weight ys (fun y => w (x,y))) := by
  unfold weight cart
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, List.map_map]
    rfl

private theorem weight_count {α : Type} (xs : List α) (w : α → F) :
    xs.countP (fun x => decide (w x = z)) = weight xs (fun x => loss (w x)) := by
  unfold weight loss
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]
    simp only [decide_eq_true_eq]

private theorem weight_three (g : F → Nat) : weight tern g = sum3 g := by
  simp only [weight, tern, sum3, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem weight_centers (g : V → Nat) : weight centers g = allCenters g := by
  simp only [centers, weight_cart, weight_three, allCenters]

private theorem weight_keys (w : Word) :
    weight allKeys (fun k => loss (w k.1 k.2.1 k.2.2)) =
    axisLoss (w false) + axisLoss (w true) := by
  simp only [allKeys, weight_cart]
  simp only [weight, signs, rows, axisLoss, rowLoss,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem check_label (f : Check) (v : V) (k : Key) :
    output f (listing (v,k)) = word (tr v f) k.1 k.2.1 k.2.2 := rfl

theorem count_eq (f : Check) :
    enumeration.countP (fun s => decide (output f s = z)) = total f := by
  rw [weight_count, enumeration]
  have e : weight (index.map listing) (fun s => loss (output f s)) =
      weight index (fun l => loss (output f (listing l))) := by
    unfold weight
    rw [List.map_map]
    rfl
  rw [e, index, weight_cart, weight_centers]
  unfold total
  apply congrArg allCenters
  funext v
  simp only [check_label]
  exact weight_keys (word (tr v f))

/-- Write a field check in its four free ternary coordinates. -/
def coordinates (f : K → F) : Check := fun v => f ⟨v⟩

/-- Degree at most three if cubic=true, at most two otherwise.
This is total degree in the four ternary coordinates. -/
def Degree (cubic : Bool) (f : K → F) : Prop := Poly cubic (coordinates f)

def checkSum (f : K → F) (s : Six) : F :=
  f s.a + f s.b + f s.c + f s.d + f s.e + f s.f

def missed (f : K → F) : Nat :=
  enumeration.countP (fun s => decide (checkSum f s = 0))

theorem missed_total (f : K → F) : missed f = total (coordinates f) :=
  count_eq (coordinates f)

theorem exact_missed :
    (∀ f : K → F, Degree true f → 81 ≤ missed f) ∧
    (∀ f : K → F, Degree false f → 324 ≤ missed f) ∧
    (∃ f : K → F, Degree true f ∧ missed f = 81) ∧
    (∃ f : K → F, Degree false f ∧ missed f = 324) := by
  obtain ⟨a,b,⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩ := exact_totals
  exact ⟨fun w hw => (missed_total w).symm ▸ a (coordinates w) hw,
    fun w hw => (missed_total w).symm ▸ b (coordinates w) hw,
    ⟨fun x => f x.vec, hf, (missed_total _).trans ef⟩,
    ⟨fun x => g x.vec, hg, (missed_total _).trans eg⟩⟩

/-- A complete enumeration by unordered six-sets. Each entry has six
distinct elements of K with zero power sums in degrees 1, 2 and 4.
The final four clauses count the entries with additional zero check sum. -/
theorem exact_field_returns :
    enumeration.length = 1296 ∧
    enumeration.Pairwise (fun s t => ¬s.items.Perm t.items) ∧
    (∀ s, Return s ↔ ∃ t ∈ enumeration, s.items.Perm t.items) ∧
    (∀ s t : Six, s.items.Perm t.items → ∀ f, checkSum f s = checkSum f t) ∧
    (∀ f : K → F, Degree true f → 81 ≤ missed f) ∧
    (∀ f : K → F, Degree false f → 324 ≤ missed f) ∧
    (∃ f : K → F, Degree true f ∧ missed f = 81) ∧
    (∃ f : K → F, Degree false f ∧ missed f = 324) :=
  ⟨length, distinct, complete, fun _ _ h f => output_perm h (coordinates f), exact_missed⟩

end FormalResearch.Discrete.FiveBlocks
