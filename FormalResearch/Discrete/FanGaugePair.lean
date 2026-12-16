import FormalResearch.Discrete.FanGaugeThird

/-!
# Grouping two columns at the exceptional ternary width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

variable {v : V} {X Y S' : V → Prop}

theorem gauge_triangle (q : Law V) (X Y Z : V → Prop) :
    q.mass X + q.mass Y + q.mass Z ≤ 1 +
      q.mass (fun x => X x ∧ Y x) + q.mass (fun x => X x ∧ Z x) +
        q.mass (fun x => Y x ∧ Z x) := by
  unfold Law.mass
  conv_rhs => lhs; lhs; lhs; rw [← q.av_const 1]
  simp only [← Law.av_add]
  apply Law.av_le
  intro a
  by_cases h : X a <;> by_cases i : Y a <;> by_cases j : Z a <;>
    norm_num [h,i,j]

theorem gauge_pair_mass (q : Law V) {v y : V} (h : v ≠ y) :
    q.p v + q.p y = q.mass (fun w => w=v ∨ w=y) := by
  rw [← Law.mass_single,← Law.mass_single,Law.mass,Law.mass,Law.mass,← Law.av_add]
  apply Law.av_congr
  intro w _
  by_cases d : w=v
  · subst w
    simp [h]
  simp [d]

theorem gauge_cheap (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (a : U.card=2) (q : 1/4 ≤ (p 0).mass Y)
    (g : 1/8 ≤ (p 1).mass X) (h : 1/16 ≤ (p 1).mass S')
    (f : 1/2 ≤ brushCol R (p 1) v) (t : 1/12 ≤ (p 0).p v)
    (shared : ∀ z, S' z → X z ∧ R (sides z v))
    (left : ∀ z y, X z → Y y → R (sides z y)) :
    Spread A p R 768 := by
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) r.size
  rw [a] at b
  rw [← Law.mass_single] at t
  have u := spread_rectangle r (by norm_num) e (by norm_num : (1:ℝ)≤4)
    (le_refl 1) (by norm_num : (1:ℝ)≤8) (le_refl 1) (by norm_num : (1:ℝ)≤3)
    (H:=fun y => y=v) (X:=X) (Y:=Y) (Z:=fun z => R (sides z v)) (S':=S')
    (by linarith only [g]) (by rw [one_mul];exact f) (by linarith only [h])
    (by rw [a];linarith only [q]) (by linarith only [b,t]) shared
    (fun z y _ _ => left z y) (fun _ _ _ _ w d => d.symm ▸ w)
  exact spread_enlarge u (by rw [a];norm_num)

end FormalResearch.Discrete.Paths.Fan
