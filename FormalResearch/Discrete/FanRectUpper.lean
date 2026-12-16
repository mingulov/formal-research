import FormalResearch.Discrete.FanRectRight

/-!
# The star constant suffices for every complete bipartite graph

The bound is independent of the number of earlier vertices.
The star is the worst width, not necessarily every width.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

theorem split_prior (p : Fin 2 → Law V) (T : Scope 2 I) (a : Assignment 2 I V) :
    (Paths.prior p).mass (pin T a) =
      (iid I (p 1)).mass (onSet (T 1) (a 1)) * (iid I (p 0)).mass (onSet (T 0) (a 0)) := by
  rw [pin_mass,Fin.prod_univ_two,iid,iid,onSet_prob,onSet_prob,mul_comm]

theorem rect_pin_right_at {W : ℝ} (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (U : Finset I) (T : Scope 2 I) (a : Assignment 2 I V)
    (ne : 1 ≤ (T 0 ∩ J).card) (low : W ≤ normal J.card p R U) :
    W * (Paths.density p R ^ (U.card * (T 0 ∩ J).card) *
      (rectLaw p R U J).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) := by
  rw [rectLaw,joint_pin,split_prior,Law.av,mul_sum,mul_sum]
  conv_rhs => lhs; rw [Law.mass,Law.av]
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  by_cases g : onSet (T 1) (a 1) x
  · simp only [g,↓reduceIte,mul_one]
    exact right_cost_at U J (T 0) h hp ne x (a 0) low
  · simp [g]

theorem rect_pin_right (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (U : Finset I) (T : Scope 2 I) (a : Assignment 2 I V)
    (ne : 1 ≤ (T 0 ∩ J).card) :
    retained J.card * (Paths.density p R ^ (U.card * (T 0 ∩ J).card) *
      (rectLaw p R U J).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) :=
  rect_pin_right_at h hp U T a ne (normal_lower h hp U)

theorem rect_pin_left_at {W : ℝ} (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (U : Finset I) (T : Scope 2 I) (a : Assignment 2 I V)
    (e : (T 0 ∩ J).card = 0) (nw : 0 ≤ W)
    (floor : W * (level p R U / Paths.density p R ^ U.card) ≤ normal J.card p R U) :
    W * (Paths.density p R ^ (T 1 ∩ U).card *
      (rectLaw p R U J).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) := by
  let Z := (iid I (p 0)).mass (onSet (T 0) (a 0))
  have g : (rectLaw p R U J).mass (pin T a) ≤
      Z * (leftLaw J.card p R U).mass (onSet (T 1) (a 1)) := by
    conv_lhs => rw [← one_mul ((rectLaw p R U J).mass _)]
    refine joint_conditional _ _ T a (fun x _ => ?_)
    simpa only [e,pow_zero] using right_charge p R U J (T 0) x (a 0)
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g
    (pow_nonneg hp.le (T 1 ∩ U).card)) nw
  rw [split_prior]
  exact f.trans (by
    rw [mul_left_comm (Paths.density p R ^ _),mul_left_comm,mul_comm Z]
    exact mul_le_mul_of_nonneg_right (leftLaw_cap_at h hp _ _ _ floor) (Law.mass_nonneg _ _))

theorem rect_pin_left (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (U : Finset I) (T : Scope 2 I) (a : Assignment 2 I V)
    (e : (T 0 ∩ J).card = 0) :
    retained J.card * (Paths.density p R ^ (T 1 ∩ U).card *
      (rectLaw p R U J).mass (pin T a)) ≤ (Paths.prior p).mass (pin T a) :=
  rect_pin_left_at h hp U T a e (retained_spec h).1.le (load_level h hp U)

theorem rect_atomic_at {A : Pattern 2 I E} {W : ℝ} (r : Rectangle A U J) (h : 2 ≤ J.card)
    (hp : 0 < Paths.density p R) (pos : 0 < W)
    (floor : W * (level p R U / Paths.density p R ^ U.card) ≤ normal J.card p R U) :
    Atomic A p R W⁻¹ := by
  have low : W ≤ normal J.card p R U := (le_mul_of_one_le_right pos.le
    ((one_le_div (pow_pos hp U.card)).mpr (level_ge p R U))).trans floor
  refine ⟨rectLaw p R U J,rect_valid r h hp,?_⟩
  intro T a
  rw [le_inv_mul_iff₀ pos,Paths.price,Fin.sum_univ_two,
    rect_left r,rect_right r]
  rcases Nat.eq_zero_or_pos (T 0 ∩ J).card with e|e
  · rw [e,Nat.mul_zero,zero_add]
    exact rect_pin_left_at h hp _ _ _ e pos.le floor
  refine le_trans ?_ (rect_pin_right_at h hp U T a e low)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le (Law.mass_one _ _) (Nat.le_add_right _ _))
      (Law.mass_nonneg _ _)) pos.le

theorem rect_upper {A : Pattern 2 I E} (r : Rectangle A U J) (h : 2 ≤ J.card) :
    Universal A (loss J.card) := by
  intro V _ p R hp
  exact rect_atomic_at r h hp (retained_spec h).1 (load_level h hp U)

theorem two_rows {A : Pattern 2 I E} (r : Rectangle A U J) (h : J.card = 2) :
    Universal A (4/3) := by
  intro V _ p R hp
  simpa only [h,loss_two] using rect_upper r h.ge p R hp

def pairRows (n : ℕ) : Pattern 2 (Site (n+1)) (Arc (n+1)) :=
  sides Prod.fst (fun e => (0,e.2))

theorem unbounded_forks (n : ℕ) :
    n < (forks (pairRows n)).card ∧ Universal (pairRows n) (4/3) := by
  let J : Finset (Site (n+1)) := {(0,true),(0,false)}
  have h : J.card = 2 := by simp [J]
  have r : Rectangle (pairRows n) univ J := by
    refine ⟨univ_nonempty,card_pos.mp (by omega),?_⟩
    rintro ⟨i,b⟩
    ext x
    rw [mem_row]
    by_cases v : i = 0
    · subst i
      have j : ((0:Fin (n+1)),b) ∈ J := by cases b <;> simp [J]
      rw [if_pos j]
      exact ⟨fun _ => mem_univ _,fun _ => ⟨(x,b),rfl,rfl⟩⟩
    · simp [pairRows,sides,J,v,Ne.symm v]
  have e : forks (pairRows n) = univ := by
    apply eq_univ_of_forall
    intro i
    have g : children (pairRows n) i = J := by
      ext j
      rw [child_iff,r.2.2]
      by_cases v : j ∈ J <;> simp [v]
    simp [forks,g,h]
  refine ⟨?_,two_rows r h⟩
  rw [e]
  simp [Site]
  omega

end FormalResearch.Discrete.Paths.Fan
