import FormalResearch.Discrete.FanJointTrace

/-!
# Any three nonunit readings determine the whole binary curve

The ratio of successive drops is strictly increasing in the low-row
ratio, even if the three indices are not equally spaced. Once identified,
the parameters reproduce every earlier and later price.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {m : ℕ}

theorem joint_exposed (hd : 2 ≤ d) (hk : d ≤ k) (v : JointCurve p R a b q)
    (w : starMass d p R < 1) : starMass k p R = a+b*q^k := by
  rw [v.exact _ hd] at w
  have g := (min_lt_iff.mp w).resolve_left (lt_irrefl _)
  rw [v.exact _ (hd.trans hk),min_eq_right]
  exact (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one v.pos.le v.small.le hk) v.scale.le) _).trans g.le

theorem joint_incompatible (hk : d < k) (hm : k < m) (n : 0 < q) (y₀ : 0 < b)
    (l : u < 1) (t : q < u)
    (f : ∀ j, j = d ∨ j = k ∨ j = m → a+b*q^j = x+y*u^j) : False := by
  have v := f d (by simp)
  have w := f k (by simp)
  have r := f m (by simp)
  have z := mul_lt_mul_of_pos_left (joint_window hk hm n t l) y₀
  have a₀ : b*(q^k-q^m) = y*(u^k-u^m) := by linarith only [w,r]
  have a₁ : b*(q^d-q^k) = y*(u^d-u^k) := by linarith only [v,w]
  rw [← mul_assoc,mul_comm (u^k-u^m),← mul_assoc b (q^d-q^k),a₀,a₁] at z
  linarith only [z]

theorem joint_identify (hk : d < k) (hm : k < m) (g : JointSignal a b q)
    (yn : 0 < y) (un : 0 < u) (ul : u < 1)
    (f : ∀ j, j = d ∨ j = k ∨ j = m → a+b*q^j = x+y*u^j) :
    a = x ∧ b = y ∧ q = u := by
  have z : q = u := by
    rcases lt_trichotomy q u with h|h|h
    · exact False.elim (joint_incompatible hk hm g.pos g.scale ul h f)
    · exact h
    exact False.elim (joint_incompatible hk hm un yn g.small h (fun j hj => (f j hj).symm))
  subst u
  have v := f d (by simp)
  have w := f k (by simp)
  have i : b = y := by
    apply mul_right_cancel₀ (sub_pos.mpr (duo_powers hk g.pos g.small)).ne'
    linarith only [v,w]
  subst y
  exact ⟨add_right_cancel v,rfl,rfl⟩

theorem joint_decode (hd : 2 ≤ d) (hk : d < k) (hm : k < m)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) (z : starMass d p R < 1) (s : JointSignal x y u)
    (f : ∀ j, j = d ∨ j = k ∨ j = m → starMass j p R = x+y*u^j) :
    JointCurve p R x y u ∧ (¬JointFull R → y = 1) ∧ (JointFull R → y = 1 → u ≤ 1-x^2) := by
  obtain ⟨a,b,q,r,v,c,w⟩ := joint_flags hd hp pl e t z
  obtain ⟨rfl,rfl,rfl⟩ := joint_identify hk hm r s.scale s.pos s.small fun j h =>
    (joint_exposed hd (by omega : d ≤ j) v z).symm.trans (f j h)
  exact ⟨v,c,w⟩

theorem joint_three {U : Type} [Fintype U] {p' : Fin 2 → Law U} {R' : (Fin 2 → U) → Prop}
    (hd : 2 ≤ d) (hk : d < k) (hm : k < m)
    (h : 0 < Paths.density p R) (l : Paths.density p R < 1)
    (h' : 0 < Paths.density p' R') (l' : Paths.density p' R' < 1)
    (t : Fintype.card V ≤ 2) (t' : Fintype.card U ≤ 2)
    (w : starMass d p R < 1)
    (f : ∀ j, j = d ∨ j = k ∨ j = m → starMass j p R = starMass j p' R') :
    ∀ j, 2 ≤ j → ∀ C, Atomic (starCopies 1 j) p R C ↔ Atomic (starCopies 1 j) p' R' C := by
  obtain ⟨a,b,q,r,v,_⟩ := joint_flags hd h l rfl t w
  have g := (f d (by simp)).symm.trans_lt w
  obtain ⟨u,_⟩ := joint_decode hd hk hm h' l' rfl t' g r fun j hj =>
    (f j hj).symm.trans (joint_exposed hd (by omega : d ≤ j) v w)
  intro j hj C
  rw [star_exp hj h l rfl,star_exp hj h' l' rfl,logTariff,logTariff,
    v.exact _ hj,u.exact _ hj]

end FormalResearch.Discrete.Paths.Fan
