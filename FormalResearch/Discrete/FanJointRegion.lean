import FormalResearch.Discrete.FanJointOdds

/-!
# All pairs of retained masses on two letters

The low-row coefficient can be eliminated from two observations.
It shrinks the gap, so move to a smaller row ratio with the same
gap. The strict comparison of odds keeps the new intercept feasible.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

def JointPair (d k : ℕ) (s t : ℝ) :=
  s = 1 ∧ t = 1 ∨ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    duoCurve d q < s ∧ s ≤ 1 ∧ s-t = q^d-q^k

theorem joint_replace (hd : 2 ≤ d) (hk : d < k) (v : JointCurve p R a b q)
    (w : starMass k p R < 1) :
    JointPair d k (starMass d p R) (starMass k p R) := by
  let s := starMass d p R
  let t := starMass k p R
  have g : t = a+b*q^k := by
    have e := v.exact _ (hd.trans hk.le)
    exact e.trans (min_eq_right ((min_lt_iff.mp (e ▸ w)).resolve_left (lt_irrefl _)).le)
  have f : s = min 1 (a+b*q^d) := v.exact _ hd
  have r : 0 < q^d-q^k := sub_pos.mpr (duo_powers hk v.pos v.small)
  have o : 0 < s-t := by
    apply sub_pos.mpr
    rw [f]
    exact lt_min w (g.trans_lt (add_lt_add_right
      (mul_lt_mul_of_pos_left (sub_pos.mp r) v.scale) _))
  have z : s-t ≤ q^d-q^k := by
    refine le_trans ?_ (mul_le_of_le_one_left r.le v.cap)
    rw [g,f,mul_sub]
    linarith only [min_le_right (1:ℝ) (a+b*q^d)]
  obtain ⟨y,n,l,e⟩ := joint_root hd hk v.pos o z
  have h := l.trans_lt v.small
  have u : s ≤ 1 := f.trans_le (min_le_left _ _)
  refine Or.inr ⟨y,n,h,?_,u,e.symm⟩
  rcases l.eq_or_lt with c|c
  · rw [c]; exact v.floor _ hd
  change _ < s
  rcases u.eq_or_lt with m|m
  · rw [m,duoCurve]
    linarith only [duo_powers (by omega : 1 < d) n h]
  have i : s = a+b*q^d := f.trans
    (min_eq_right ((min_lt_iff.mp (f.symm.trans_lt m)).resolve_left (lt_irrefl _)).le)
  have k₀ : y^d-y^k = b*(q^d-q^k) := by rw [e,i,g]; ring
  have j := joint_odds hd hk n c v.small
  rw [k₀,mul_comm b,mul_assoc] at j
  have b₀ := lt_of_mul_lt_mul_left j r.le
  unfold duoCurve
  linarith only [b₀,i,v.slack]

theorem joint_necessary (hd : 2 ≤ d) (hk : d < k)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    JointPair d k (starMass d p R) (starMass k p R) := by
  have f := (star_copy_value (hd.trans hk.le) hp pl e).2.1
  rcases f.eq_or_lt with w|w
  · have g := (jump_bound hd hk.le hp pl e).1
    rw [contrast_retained hd (hd.trans hk.le) hp pl e,w,div_one] at g
    exact Or.inl ⟨le_antisymm (star_copy_value hd hp pl e).2.1 g,w⟩
  obtain ⟨a,b,q,r⟩ := joint_curve (hd.trans hk.le) hp pl e t w
  exact joint_replace hd hk r w

end FormalResearch.Discrete.Paths.Fan
