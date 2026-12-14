import FormalResearch.Discrete.TourWords
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Subtour lower bound and a cheapest cyclic extension

The LP uses oriented mass one in each direction per vertex. A symmetric
solution additionally has equal opposed arc masses at most 1/2, i.e.
undirected edge weights twice these masses. No LP solver or dual-feasibility
oracle is assumed. The only LP data used in rounding are nonnegativity
and the proper nonempty cuts.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

open Classical

variable [Fintype G]

abbrev Arcs (G : Type) := G → G → ℝ

def cut (p : Arcs G) (S : Set G) : ℝ :=
  ∑ x, ∑ y, if x ∈ S ∧ y ∉ S then p x y else 0

structure Feasible (p : Arcs G) : Prop where
  range : ∀ x y, 0 ≤ p x y ∧ p x y ≤ 1
  loops : ∀ x, p x x = 0
  outgoing : ∀ x, ∑ y, p x y = 1
  incoming : ∀ y, ∑ x, p x y = 1
  cuts : ∀ S : Set G, S.Nonempty → S ≠ Set.univ → 1 ≤ cut p S

structure Undirected (p : Arcs G) : Prop extends Feasible p where
  symmetric : ∀ x y, p x y = p y x
  cap : ∀ x y, 2 * p x y ≤ 1

def price (c : Metric G) (p : Arcs G) := ∑ x, ∑ y, p x y * c.w (y-x)

def crossing (p : Arcs G) (H : AddSubgroup G) :=
  ∑ x, ∑ y, if y-x ∈ H then 0 else p x y

def rebate (c : Metric G) (H : AddSubgroup G) (v : ℝ) (x : G) :=
  if x ∈ H then 0 else c.w x - v

def budget (c : Metric G) (p : Arcs G) (H : AddSubgroup G) (v : ℝ) :=
  (H.index:ℝ)*v + ∑ x, ∑ y, p x y * rebate c H v (y-x)

def FloorAt (c : Metric G) (H : AddSubgroup G) (v : ℝ) :=
  ∀ x, x ∉ H → v ≤ c.w x

variable {c : Metric G} {p : Arcs G} {H K : AddSubgroup G}
  {v : ℝ} {a b x y : G}

theorem bottom_budget (c : Metric G) (p : Arcs G) : budget c p ⊥ 0 = price c p := by
  have eq (a : G) : rebate c ⊥ 0 a = c.w a := by
    by_cases h : a = 0 <;> simp [h,rebate,c.zero]
  simp [budget,price,eq]

theorem top_budget (c : Metric G) (p : Arcs G) (v : ℝ) : budget c p ⊤ v = v := by
  simp [budget,rebate,AddSubgroup.index_top]

theorem coset_cuts (p : Arcs G) (H : AddSubgroup G) [Fintype (G ⧸ H)] :
    (∑ q : G ⧸ H, cut p {x | (x : G ⧸ H) = q}) = crossing p H := by
  unfold cut crossing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (x : G ⧸ H)]
  · simp only [Set.mem_ofPred_eq,QuotientAddGroup.eq_iff_sub_mem]
    by_cases e : y-x ∈ H <;> simp [e]
  · intro q _ h
    simp [Ne.symm h]
  · simp

theorem Feasible.crossing_lb (hp : Feasible p) (h : H ≠ ⊤) :
    (H.index:ℝ) ≤ crossing p H := by
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  rw [← coset_cuts]
  have each (q : G ⧸ H) : 1 ≤ cut p {x | (x : G ⧸ H) = q} := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    apply hp.cuts {z : G | (z : G ⧸ H) = (x : G ⧸ H)} ⟨x,rfl⟩
    intro full
    apply h
    apply top_unique
    intro y _
    have hy : (y+x : G) ∈ {z : G | (z : G ⧸ H) = (x : G ⧸ H)} := by
      rw [full]; trivial
    change ((y+x : G) : G ⧸ H) = (x : G ⧸ H) at hy
    simpa using QuotientAddGroup.eq_iff_sub_mem.mp hy
  have total := Finset.sum_le_sum (s := Finset.univ) (fun q _ => each q)
  simpa [AddSubgroup.index,Nat.card_eq_fintype_card] using total

/-- The order-r cyclic quotient K/H with explicit representatives. -/
structure Extension (H K : AddSubgroup G) (a : G) (r : ℕ) : Prop where
  incl : H ≤ K
  outside : a ∉ H
  inside : a ∈ K
  span : ∀ x, x ∈ K → ∃ j : ℕ, j < r ∧ x - j • a ∈ H
  turns : r • a ∈ H
  factor : H.index = r*K.index
  two : 2 ≤ r

variable {r : ℕ}

theorem Extension.descend (e : Extension H K a r) : K.index < H.index := by
  have hm := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  rw [e.factor]
  nlinarith [e.two]

omit [Fintype G] in
theorem Extension.flip (e : Extension H K a r) : Extension H K (-a) r := by
  refine ⟨e.incl,by simpa using e.outside,K.neg_mem e.inside,?_,
    by simpa using H.neg_mem e.turns,e.factor,e.two⟩
  intro x hx
  obtain ⟨j,hj,h⟩ := e.span (-x) (K.neg_mem hx)
  refine ⟨j,hj,?_⟩
  rw [smul_neg,show x - -(j • a) = -(-x - j • a) by abel]
  exact H.neg_mem h

theorem next_extension (h : a ∉ H) :
    Extension H (H ⊔ AddSubgroup.zmultiples a) a
      (H.relIndex (H ⊔ AddSubgroup.zmultiples a)) := by
  let K := H ⊔ AddSubgroup.zmultiples a
  let r := H.relIndex K
  change Extension H K a r
  have inside : a ∈ K := (le_sup_right : AddSubgroup.zmultiples a ≤ K)
    (AddSubgroup.mem_zmultiples a)
  have incl : H ≤ K := le_sup_left
  have turn : r • a ∈ H := H.nsmul_relIndex_mem inside
  have fact : r*K.index = H.index := AddSubgroup.relIndex_mul_index incl
  have pos : 0 < r := by
    have := H.index_ne_zero_of_finite
    by_contra hl
    have : r = 0 := by omega
    rw [this,zero_mul] at fact
    exact H.index_ne_zero_of_finite fact.symm
  have ne : r ≠ 1 := fun e => h ((AddSubgroup.relIndex_eq_one.mp e) inside)
  refine ⟨incl,h,inside,?_,turn,fact.symm,by omega⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  have hk := Int.emod_nonneg k (by omega : (r:ℤ) ≠ 0)
  have lt := Int.emod_lt_of_pos k (by omega : (0:ℤ) < r)
  refine ⟨(k%r).toNat,by omega,?_⟩
  have decomp : k = (k%r).toNat + (k/r)*(r:ℤ) := by
    rw [Int.toNat_of_nonneg hk,mul_comm]
    exact (Int.emod_add_mul_ediv k r).symm
  have eq : k • a = (k%r).toNat • a + (k/r) • (r • a) := by
    conv => lhs; rw [decomp]
    rw [add_smul,mul_smul,natCast_zsmul,natCast_zsmul]
  rw [eq,show y + ((k%r).toNat • a + (k/r) • (r • a)) - (k%r).toNat • a =
    y + (k/r) • (r • a) by abel]
  exact H.add_mem hy (H.zsmul_mem turn _)

structure Greedy (c : Metric G) (H K : AddSubgroup G) (a : G) (r : ℕ) : Prop
    extends Extension H K a r where
  cheapest : FloorAt c H (c.w a)

theorem greedy_exists (c : Metric G) (h : H ≠ ⊤) :
    ∃ (K : AddSubgroup G) (a : G) (r : ℕ), Greedy c H K a r := by
  have ne : (Finset.univ.filter (fun x => x ∉ H)).Nonempty := by
    by_contra k
    exact h (top_unique fun x _ => by by_contra no; exact k ⟨x,by simp [no]⟩)
  obtain ⟨a,ha,le⟩ := Finset.exists_min_image _ c.w ne
  exact ⟨_,_,_,next_extension (Finset.mem_filter.mp ha).2,
    fun x hx => le x (by simp [hx])⟩

omit [Fintype G] in
theorem Greedy.next_floor (g : Greedy c H K a r) : FloorAt c K (c.w a) :=
  fun x hx => g.cheapest x (fun he => hx (g.incl he))

theorem Greedy.lower (g : Greedy c H K a r) (hp : Feasible p) (fl : FloorAt c H v) :
    (K.index:ℝ)*((r:ℝ)-1)*c.w a + budget c p K (c.w a) ≤ budget c p H v := by
  have h : H ≠ ⊤ := fun e => g.outside (by rw [e]; trivial)
  have rate := fl _ g.outside
  have paid := mul_le_mul_of_nonneg_right (hp.crossing_lb h) (sub_nonneg.mpr rate)
  have each (x y : G) :
      (if y-x ∈ H then 0 else p x y) * (c.w a-v) + p x y * rebate c K (c.w a) (y-x)
        ≤ p x y * rebate c H v (y-x) := by
    by_cases hm : y-x ∈ H
    · simp [rebate,hm,g.incl hm]
    by_cases hm' : y-x ∈ K
    · simp only [rebate,hm,hm',if_true,if_false,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (g.cheapest _ hm) _) (hp.range x y).1
    · simp only [rebate,hm,hm',if_false]
      exact le_of_eq (by ring)
  have s := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => each x y
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at s
  unfold crossing at paid
  unfold budget
  have rel : (H.index:ℝ) = (r:ℝ)*K.index := by exact_mod_cast g.factor
  rw [rel] at paid ⊢
  linarith


end FormalResearch.Discrete.AbelianTSP
