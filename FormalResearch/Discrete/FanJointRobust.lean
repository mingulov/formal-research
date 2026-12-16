import FormalResearch.Discrete.FanJointGap

/-!
# Two fixed inputs defeat every approximate binary support

For each three-element degree set there is positive multiplicative
error which no two-letter support can achieve uniformly. One target
per support class suffices.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {m : ℕ}

theorem joint_mode_gap (hd : 2 ≤ d) (hk : d < k) (hm : k < m) (δ : Bool) :
    ∃ v : ℝ, 0 < v ∧ ∀ ε, 0 ≤ ε → ε ≤ v → JointSeparated d k m ε δ := by
  obtain ⟨a,b,q,r,s,f⟩ := joint_reference δ
  obtain ⟨v,n,o⟩ := joint_positive_gap hd hk hm δ r s f
  refine ⟨v,n,?_⟩
  let w (j : ℕ) := min 1 (a+b*q^j)
  have t := (joint_trace_iff w).mpr (Or.inr ⟨a,b,q,r,fun _ _ => rfl⟩)
  obtain ⟨U,_,p,G,c,h,l,e⟩ := t
  intro ε y z
  refine ⟨U,inferInstance,p,G,c,h,l,?_⟩
  intro V _ p' R c' b' h' l'
  obtain ⟨u,i,g⟩ := joint_closed_fit h' l' rfl c'
  rw [b'] at i
  by_contra! j
  have t (r' : ℕ) (g' : r' = d ∨ r' = k ∨ r' = m) : |a+b*q^r'-jointReading u r'| ≤ v := by
    have hr : 2 ≤ r' := by omega
    obtain ⟨f₀,f₁⟩ := j _ g'
    rw [(single_price hr h l rfl).2.1,(single_price hr h' l' rfl).2.1] at f₀ f₁
    have t₀ := joint_relative (single_price hr h l rfl).1 (single_price hr h' l' rfl).1
      (star_copy_value hr h l rfl).2.1 (star_copy_value hr h' l' rfl).2.1 y f₀ f₁
    have k₀ : a+b*q^r' ≤ 1 := (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r.pos.le r.small.le hr) r.scale.le)
      _).trans s.le
    rw [e _ hr,g _ hr,show w r' = a+b*q^r' from min_eq_right k₀] at t₀
    exact t₀.trans z
  exact (o u i).not_ge (max_le (t d (by simp)) (max_le (t k (by simp)) (t m (by simp))))

theorem joint_robust (hd : 2 ≤ d) (hk : d < k) (hm : k < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, JointSeparated d k m ε δ := by
  obtain ⟨u,n,f⟩ := joint_mode_gap hd hk hm false
  obtain ⟨v,l,g⟩ := joint_mode_gap hd hk hm true
  have h := lt_min n l
  refine ⟨min u v,h,?_⟩
  intro δ
  cases δ
  · exact f _ h.le (min_le_left _ _)
  exact g _ h.le (min_le_right _ _)

end FormalResearch.Discrete.Paths.Fan
