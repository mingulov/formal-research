import FormalResearch.Discrete.TourDirected
import FormalResearch.Discrete.TourSnake

/-!
# Symmetric subtour approximation

A single lift is enough except near the top of the subgroup chain.
If the quotient has just two levels or is one of the exceptional
products 2×3 and 2×4, compare with the snake. For a terminal quotient
of order two keep a zero-sum cycle through the remaining lifts.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

variable [Fintype G]
variable {H K L M : AddSubgroup G} {r s t : ℕ} {a b d : G} {c : Metric G}
  {p : Arcs G} {v : ℝ}

def Good (c : Metric G) (p : Arcs G) (H : AddSubgroup G) (v : ℝ) :=
  ∃ l, Cycle H l ∧ 9*cost c l ≤ 10*budget c p H v

def ExactBalance (c : Metric G) (p : Arcs G) (H : AddSubgroup G) (v : ℝ) :=
  ∃ l, Balanced H l ∧ cost c l ≤ budget c p H v

theorem ExactBalance.good (h : ExactBalance c p H v) (hp : Feasible p)
    (fl : FloorAt c H v) (hv : 0 ≤ v) : Good c p H v := by
  obtain ⟨l,hl,le⟩ := h
  exact ⟨l,hl.toCycle,by linarith [floor_budget p hp fl, mul_nonneg (Nat.cast_nonneg (α:=ℝ) H.index) hv]⟩

theorem ExactBalance.lift (g : Greedy c H K a r) (sym : c.Symmetric)
    (hp : Feasible p) (fl : FloorAt c H v) (ev : Even K.index)
    (h : ExactBalance c p K (c.w a)) : ExactBalance c p H v := by
  obtain ⟨l,old,le⟩ := h
  obtain ⟨u,bal,eq⟩ := g.toExtension.lift_balanced sym old ev
  refine ⟨u,bal,?_⟩
  rw [eq]
  exact (add_le_add le_rfl le).trans (g.lower hp fl)

theorem last_two (g : Greedy c H K a r) (j : Greedy c K ⊤ b 2)
    (sym : c.Symmetric) (hp : Feasible p) (fl : FloorAt c H v) :
    ExactBalance c p H v := by
  obtain ⟨u,_,eq,bal⟩ := two_level_snake g.toExtension j.toExtension sym
  refine ⟨u,bal (.inl (by decide)),?_⟩
  have low := j.last_bound hp g.next_floor
  rw [eq]
  simp only [Nat.cast_ofNat,sub_self,zero_mul,add_zero]
  exact (add_le_add le_rfl low).trans (g.lower hp fl)

theorem product_two {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (eq : 2 = m*n) :
    m = 2 ∧ n = 1 := by
  have a : m ≤ m*n := Nat.le_mul_of_pos_right _ hn
  have b : 2*n ≤ m*n := Nat.mul_le_mul_right _ hm
  omega

theorem last_two_of_index (g : Greedy c H K a r) (idx : K.index = 2)
    (sym : c.Symmetric) (hp : Feasible p) (fl : FloorAt c H v) :
    ExactBalance c p H v := by
  have ne : K ≠ ⊤ := by intro h; rw [h,AddSubgroup.index_top] at idx; contradiction
  obtain ⟨L,b,s,j⟩ := greedy_exists c ne
  obtain ⟨rfl,h⟩ := product_two j.two (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
    (idx.symm.trans j.factor)
  have := AddSubgroup.index_eq_one.mp h
  subst L
  exact last_two g j sym hp fl

theorem min_excess {A D m : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 2 ≤ m) :
    9*A ≤ 2*m*A+m*D ∨ 9*((m-2)*D) ≤ 2*m*A+m*D := by
  by_cases h : 9 ≤ 2*m
  · left
    exact (mul_le_mul_of_nonneg_right h ha).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith) hd))
  by_contra! hno
  have h1 := mul_lt_mul_of_pos_left hno.1 (show 0 < 2*m by linarith)
  have h2 := mul_lt_mul_of_pos_left hno.2 (show 0 < 9-2*m by linarith)
  have h3 := mul_nonneg (sq_nonneg (m-3)) hd
  linarith only [h1,h2,h3]

theorem good_of_options {A D m B : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 2 ≤ m)
    (eq : B = 2*m*A+m*D) (low : B ≤ budget c p H v)
    (first : ∃ l, Cycle H l ∧ cost c l ≤ B+A)
    (second : ∃ l, Cycle H l ∧ cost c l ≤ B+(m-2)*D) : Good c p H v := by
  rcases min_excess ha hd hm with h|h
  · obtain ⟨l,tour,le⟩ := first
    exact ⟨l,tour,by linarith⟩
  · obtain ⟨l,tour,le⟩ := second
    exact ⟨l,tour,by linarith⟩

theorem two_levels (g : Greedy c H K a r) (j : Greedy c K ⊤ b s) (sym : c.Symmetric)
    (hp : Feasible p) (fl : FloorAt c H v) : Good c p H v := by
  have idx : K.index = s := by simpa [AddSubgroup.index_top] using j.factor
  have ha : 0 ≤ (r:ℝ)*c.w a/2 := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (c.nonneg _)) (by norm_num)
  have hd := sub_nonneg.mpr (g.next_floor _ j.outside)
  have hm : (2:ℝ) ≤ s := by exact_mod_cast j.two
  have low : inc c K r a + (s:ℝ)*c.w b ≤ budget c p H v :=
    (add_le_add le_rfl (j.last_bound hp g.next_floor)).trans (g.lower hp fl)
  apply good_of_options ha hd hm _ low
  · obtain ⟨u,eq⟩ := j.toExtension.basic_cycle c
    obtain ⟨l,tour,le⟩ := g.toExtension.lift_symmetric sym u
    have h : (2:ℝ)*(↑(r/2:ℕ):ℝ) ≤ r := by exact_mod_cast (show 2*(r/2) ≤ r by omega)
    exact ⟨l,tour,by rw [eq] at le; linarith [mul_le_mul_of_nonneg_right h (c.nonneg a)]⟩
  · obtain ⟨l,tour,eq,_⟩ := two_level_snake g.toExtension j.toExtension sym
    exact ⟨l,tour,le_of_eq eq⟩
  · unfold inc
    rw [idx]
    ring

theorem exceptional_three (g : Greedy c H K a 2) (j : Greedy c K L b 2)
    (k : Greedy c L ⊤ d t) (sym : c.Symmetric) (hp : Feasible p)
    (fl : FloorAt c H v) : Good c p H v := by
  have idx : L.index = t := by simpa [AddSubgroup.index_top] using k.factor
  have ha := add_nonneg (c.nonneg a) (c.nonneg b)
  have hd := sub_nonneg.mpr (j.next_floor _ k.outside)
  have hm : (2:ℝ) ≤ t := by exact_mod_cast k.two
  have sub : inc c L 2 b + (t:ℝ)*c.w d ≤ budget c p K (c.w a) :=
    (add_le_add le_rfl (k.last_bound hp j.next_floor)).trans (j.lower hp g.next_floor)
  have low : inc c K 2 a + (inc c L 2 b + (t:ℝ)*c.w d) ≤ budget c p H v :=
    (add_le_add le_rfl sub).trans (g.lower hp fl)
  apply good_of_options ha hd hm _ low
  · obtain ⟨u,eq⟩ := k.toExtension.basic_cycle c
    obtain ⟨l,tour,le⟩ := j.toExtension.lift_symmetric sym u
    obtain ⟨l',tour',le'⟩ := g.toExtension.lift_symmetric sym tour
    rw [eq] at le
    norm_num at le le'
    exact ⟨l',tour',by linarith⟩
  · obtain ⟨l,_,eq,bal⟩ := two_level_snake j.toExtension k.toExtension sym
    obtain ⟨l',tour',eq'⟩ := g.toExtension.lift_balanced sym (bal (.inr rfl))
      (by rw [j.factor]; exact even_two_mul _)
    exact ⟨l',tour'.toCycle,by rw [eq',eq]; linarith⟩
  · unfold inc
    rw [j.factor,idx]
    push_cast
    ring

theorem threshold_failure {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 3 ≤ n)
    (bad : s*n*(r-1) < 9*(r/2)) : r = 2 ∧ s = 2 ∧ n ≤ 4 := by
  have mn : 6 ≤ s*n := Nat.mul_le_mul hs hn
  have h := Nat.mul_le_mul_right (r-1) mn
  have eq : r = 2 := by omega
  rw [eq] at bad
  have a : 2*n ≤ s*n := Nat.mul_le_mul_right _ hs
  have b : s*3 ≤ s*n := Nat.mul_le_mul_left _ hn
  omega

theorem index_four {s n m : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) (hm : m ≤ 4)
    (eq : m = s*n) : m = 4 ∧ n = 2 := by
  have a : 2*n ≤ s*n := Nat.mul_le_mul_right _ hs
  omega

theorem lift_good (g : Greedy c H K a r) (sym : c.Symmetric) (hp : Feasible p)
    (fl : FloorAt c H v) (bound : 9*(r/2) ≤ K.index*(r-1))
    (h : Good c p K (c.w a)) : Good c p H v := by
  obtain ⟨u,tour,le⟩ := h
  obtain ⟨l,tour',le'⟩ := g.toExtension.lift_symmetric sym tour
  have hr : 1 ≤ r := le_trans (by decide) g.two
  have b : (9:ℝ)*(↑(r/2:ℕ):ℝ) ≤ K.index*((r:ℝ)-1) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hr]
    exact_mod_cast bound
  unfold inc at le'
  exact ⟨l,tour',by linarith [g.lower hp fl,mul_le_mul_of_nonneg_right b (c.nonneg a)]⟩

theorem symmetric_round (sym : c.Symmetric) (hp : Feasible p) (h : H ≠ ⊤)
    (fl : FloorAt c H v) (hv : 0 ≤ v) : Good c p H v := by
  induction heq : H.index using Nat.strong_induction_on generalizing H v with
  | h n ih =>
    obtain ⟨K,a,r,g⟩ := greedy_exists c h
    by_cases tk : K = ⊤
    · subst K
      obtain ⟨tour,eq⟩ := g.toExtension.basic_cycle c
      exact ⟨_,tour,by rw [eq]; linarith [g.last_bound hp fl, mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (c.nonneg a)]⟩
    by_cases thresh : 9*(r/2) ≤ K.index*(r-1)
    · apply lift_good g sym hp fl thresh
      exact ih K.index (by rw [← heq]; exact g.descend) tk g.next_floor (c.nonneg a) rfl
    obtain ⟨L,b,s,j⟩ := greedy_exists c tk
    by_cases tl : L = ⊤
    · subst L
      exact two_levels g j sym hp fl
    by_cases small : L.index = 2
    · have h1 := last_two_of_index j small sym hp g.next_floor
      have ev : Even K.index := by rw [j.factor,small,Nat.mul_comm]; exact even_two_mul _
      exact (ExactBalance.lift g sym hp fl ev h1).good hp fl hv
    have three : 3 ≤ L.index := by have := index_two tl; omega
    rw [j.factor] at thresh
    obtain ⟨rfl,rfl,idx⟩ := threshold_failure g.two j.two three (lt_of_not_ge thresh)
    obtain ⟨M,d,t,k⟩ := greedy_exists c tl
    by_cases tm : M = ⊤
    · subst M
      exact exceptional_three g j k sym hp fl
    obtain ⟨h4,h2⟩ := index_four k.two (index_two tm) idx k.factor
    have h1 := last_two_of_index k h2 sym hp j.next_floor
    have h2' := ExactBalance.lift j sym hp g.next_floor (by rw [h4]; decide) h1
    have ev : Even K.index := by rw [j.factor]; exact even_two_mul _
    exact (ExactBalance.lift g sym hp fl ev h2').good hp fl hv

/-- Symmetric prices permit rounding to ten ninths, even starting
from the relaxation without arc symmetry. -/
theorem symmetric_upper (sym : c.Symmetric) (hn : 3 ≤ Nat.card G) (hp : Feasible p) :
    ∃ t, Cycle ⊥ t ∧ 9*cost c t ≤ 10*price c p := by
  have h := symmetric_round sym hp (proper_bot hn) (v:=0) (fun x _ => c.nonneg x) le_rfl
  unfold Good at h
  rwa [bottom_budget] at h


end FormalResearch.Discrete.AbelianTSP
