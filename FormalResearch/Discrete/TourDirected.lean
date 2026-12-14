import FormalResearch.Discrete.TourLift

/-!
# Directed subtour approximation

Rounding proof by induction on the subgroup index. We retain the
finite-order improvement 3/2−1/n, not just the limiting constant.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

variable [Fintype G]
variable {H K : AddSubgroup G} {r : ℕ} {a : G} {c : Metric G}
  {p : Arcs G} {v : ℝ}

theorem index_two (h : H ≠ ⊤) : 2 ≤ H.index := by
  have hn := H.index_ne_zero_of_finite
  have h1 : H.index ≠ 1 := fun e => h (AddSubgroup.index_eq_one.mp e)
  omega

theorem floor_budget (p : Arcs G) (hp : Feasible p) (fl : FloorAt c H v) :
    (H.index:ℝ)*v ≤ budget c p H v := by
  unfold budget
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (hp.range x y).1
  unfold rebate
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (fl _ ‹_›)

theorem Greedy.last_bound (g : Greedy c H ⊤ a r) (hp : Feasible p)
    (fl : FloorAt c H v) : (r:ℝ)*c.w a ≤ budget c p H v := by
  have h := g.lower hp fl
  rw [top_budget,AddSubgroup.index_top,Nat.cast_one] at h
  linarith

theorem directed_step {n m r w b B y z : ℝ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : n = r*m) (hw : 0 ≤ w) (hb : m*w ≤ b)
    (low : m*(r-1)*w + b ≤ B)
    (lift : z ≤ m*(r-1)*w + y + (r-1)*w)
    (ih : 2*m*y ≤ (3*m-2)*b) :
    2*n*z ≤ (3*n-2)*B := by
  subst n
  have h : 0 ≤ r*m := mul_nonneg (by linarith) (by linarith)
  have he : 0 ≤ 3*(r*m)-2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left low he
  have h2 := mul_le_mul_of_nonneg_left lift (show 0 ≤ 2*(r*m) by linarith)
  have h3 := mul_le_mul_of_nonneg_left ih (show 0 ≤ r by linarith)
  have h4 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(r-1) by linarith)
  have h5 : 0 ≤ r*m*(m-2)*((r-1)*w) := mul_nonneg
    (mul_nonneg h (by linarith)) (mul_nonneg (by linarith) hw)
  linarith only [h1,h2,h3,h4,h5]

theorem directed_round (c : Metric G) (hp : Feasible p) (h : H ≠ ⊤)
    (fl : FloorAt c H v) :
    ∃ t, Cycle H t ∧ 2*(H.index:ℝ)*cost c t ≤ (3*(H.index:ℝ)-2)*budget c p H v := by
  induction heq : H.index using Nat.strong_induction_on generalizing H v with
  | h n ih =>
    obtain ⟨K,a,r,g⟩ := greedy_exists c h
    have hr : (2:ℝ) ≤ r := by exact_mod_cast g.two
    by_cases tk : K = ⊤
    · subst K
      have idx : H.index = r := by simpa [AddSubgroup.index_top] using g.factor
      obtain ⟨tour,eq⟩ := g.toExtension.basic_cycle c
      refine ⟨_,tour,?_⟩
      rw [eq,← heq,idx]
      have h1 := mul_le_mul_of_nonneg_left (g.last_bound hp fl)
        (show 0 ≤ 3*(r:ℝ)-2 by linarith)
      have h2 := mul_nonneg (show 0 ≤ (r:ℝ)-2 by linarith)
        (mul_nonneg (show 0 ≤ (r:ℝ) by linarith) (c.nonneg a))
      linarith only [h1,h2]
    have hm : (2:ℝ) ≤ K.index := by exact_mod_cast index_two tk
    obtain ⟨u,tour,le⟩ := ih K.index (by rw [← heq]; exact g.descend)
      tk g.next_floor rfl
    obtain ⟨t,tour',le'⟩ := g.toExtension.lift_directed c tour
    refine ⟨t,tour',?_⟩
    rw [← heq]
    exact directed_step hm hr (by exact_mod_cast g.factor) (c.nonneg a)
      (floor_budget p hp g.next_floor) (g.lower hp fl) le' le

omit [Fintype G] in
theorem proper_bot (hn : 3 ≤ Nat.card G) : (⊥ : AddSubgroup G) ≠ ⊤ := by
  intro e
  have h := congrArg AddSubgroup.index e
  rw [AddSubgroup.index_bot,AddSubgroup.index_top] at h
  omega

/-- For every feasible LP point there is an actual Hamiltonian tour
of price at most (3/2−1/n) times that point's objective. -/
theorem directed_upper (c : Metric G) (hn : 3 ≤ Nat.card G) (hp : Feasible p) :
    ∃ t, Cycle ⊥ t ∧
      2*(Nat.card G:ℝ)*cost c t ≤ (3*(Nat.card G:ℝ)-2)*price c p := by
  obtain ⟨t,h,le⟩ := directed_round c hp (proper_bot hn) (v:=0) (fun x _ => c.nonneg x)
  rw [bottom_budget,AddSubgroup.index_bot] at le
  exact ⟨t,h,le⟩


end FormalResearch.Discrete.AbelianTSP
