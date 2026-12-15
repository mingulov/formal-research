import FormalResearch.Discrete.TourForward
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Directed optima and least universal constant

Parity and its complement are genuine subtour cuts. They certify
the fractional price exactly. The finite-order improvement and the
integrality of total displacement pin down the tour price as well.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

open Classical

variable {r : ℕ} [NeZero (2*r)]

def evenSide (r : ℕ) := {x : RingN r | parity r x = 0}

theorem even_proper (r : ℕ) [NeZero (2*r)] :
    (evenSide r).Nonempty ∧ evenSide r ≠ Set.univ := by
  refine ⟨⟨0,map_zero _⟩,?_⟩
  intro e
  have h : (1:RingN r) ∈ evenSide r := by rw [e]; trivial
  exact one_ne_zero ((map_one (parity r)).symm.trans h)

def exitCharge (p : Arcs (RingN r)) (S : Set (RingN r)) (x y : RingN r) :=
  if x ∈ S ∧ y ∉ S then p x y else 0

theorem forward_arc {p : Arcs (RingN r)} (hp : Feasible p) (x y : RingN r) :
    2*p x y + exitCharge p (evenSide r) x y + exitCharge p (evenSide r)ᶜ x y ≤
      p x y * (forwardMetric r).w (y-x) := by
  unfold exitCharge
  by_cases eq : y = x
  · subst y; simp [hp.loops]
  have hw := forward_two (sub_ne_zero.mpr eq)
  have hc : (forwardMetric r).w (y-x) = (forward (y-x):ℝ) := rfl
  rw [hc]
  by_cases cheap : forward (y-x) = 2
  · have eq' := cheap_even cheap
    rw [map_sub,sub_eq_zero] at eq'
    have side : y ∈ evenSide r ↔ x ∈ evenSide r := by simp [evenSide,eq']
    by_cases h : x ∈ evenSide r <;> simp [side,cheap,h,mul_comm]
  have heavy : (3:ℝ) ≤ forward (y-x) := by exact_mod_cast (show 3 ≤ forward (y-x) by omega)
  have nn := (hp.range x y).1
  have le := mul_le_mul_of_nonneg_left heavy nn
  by_cases hx : x ∈ evenSide r <;> by_cases hy : y ∈ evenSide r <;>
    simp [hx,hy] <;> linarith

theorem forward_lp_lower {p : Arcs (RingN r)} (hp : Feasible p) :
    4*(r:ℝ)+2 ≤ price (forwardMetric r) p := by
  obtain ⟨hne,hp'⟩ := even_proper r
  have h1 := hp.cuts _ hne hp'
  have h2 := hp.cuts _ (complement_proper hne hp').1 (complement_proper hne hp').2
  have total := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun y _ => forward_arc hp x y
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hp.outgoing] at total
  have count : (∑ _x : RingN r, (1:ℝ)) = 2*(r:ℝ) := by
    simp [ZMod.card,RingN]
  rw [count] at total
  calc
    _ = 2*(2*(r:ℝ))+1+1 := by ring
    _ ≤ 2*(2*(r:ℝ)) + cut p (evenSide r) + cut p (evenSide r)ᶜ :=
      add_le_add (add_le_add le_rfl h1) h2
    _ ≤ _ := total

theorem forward_tour (hr : 3 ≤ r) :
    ∃ l, Cycle ⊥ l ∧ cost (forwardMetric r) l = 6*(r:ℝ) := by
  obtain ⟨p,hp,e⟩ := forward_lp hr
  have hn : 3 ≤ Nat.card (RingN r) := by rw [ring_card]; omega
  obtain ⟨l,h,le⟩ := directed_upper (forwardMetric r) hn hp
  obtain ⟨k,hk,eq⟩ := forward_multiple hr h
  rw [ring_card,e,eq] at le
  push_cast at le
  have h3 : k = 3 := by
    by_contra ht
    have hc : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have h' := mul_le_mul_of_nonneg_left hc (sq_nonneg (r:ℝ))
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  exact ⟨l,h,by rw [eq,h3]; push_cast; ring⟩

theorem directed_sharp (hr : 3 ≤ r) :
    (∃ p, Feasible p ∧ price (forwardMetric r) p = 4*(r:ℝ)+2) ∧
    (∀ p, Feasible p → 4*(r:ℝ)+2 ≤ price (forwardMetric r) p) ∧
    (∃ l, Cycle ⊥ l ∧ cost (forwardMetric r) l = 6*(r:ℝ)) ∧
    (∀ l, Cycle ⊥ l → 6*(r:ℝ) ≤ cost (forwardMetric r) l) :=
  ⟨forward_lp hr,fun _ hp => forward_lp_lower hp,forward_tour hr,fun _ h => forward_lower hr h⟩

/-- No smaller constant works, already for cyclic groups. -/
theorem directed_supremum {q : ℝ} (hq : q < 3/2) :
    ∃ (r : ℕ) (_hr : 3 ≤ r) (_ne : NeZero (2*r)) (p : Arcs (RingN r)),
      Feasible p ∧ ∀ l, Cycle ⊥ l → q*price (forwardMetric r) p < cost (forwardMetric r) l := by
  have pos : 0 < 6-4*q := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*q/(6-4*q))
  let r := n+3
  have hr : 3 ≤ r := by unfold r; omega
  let : NeZero (2*r) := ⟨by omega⟩
  obtain ⟨p,hp,eq⟩ := forward_lp hr
  refine ⟨r,hr,inferInstance,p,hp,?_⟩
  intro l tour
  rw [eq]
  have threshold : 2*q < (r:ℝ)*(6-4*q) := (div_lt_iff₀ pos).mp <|
    hn.trans_le (by exact_mod_cast (show n ≤ r by unfold r; omega))
  linarith [forward_lower hr tour]


end FormalResearch.Discrete.AbelianTSP
