import FormalResearch.Discrete.FanHingeOnsetLeft

/-!
# The lower logarithmic transition, within square-root displacement
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {u v t s x y z g H B T N Z F q Y X c r : ℝ}
variable {bs ds : ℕ → ℕ} {o : Bool}

theorem hinge_onset_compare (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d)
    (l : (hingeGap b d 2)^2 ≤ d) :
    hingeOnset a b d ≤ hingeLoss a * mesaFactor a b d ∧
      mesaFactor a b d ≤ exp 1 * hingeOnset a b d := by
  let q := hingeGap b d 2
  have g : q=(d:ℝ)*log 2-log (mesaB b d) := rfl
  have b' : 1 ≤ b := by omega
  obtain ⟨u,p,j,_,_,_,n,m⟩ := mesa_data a b' k
  obtain ⟨i,t⟩ := hinge_onset_rate a b' k (q:=q) rfl l
  obtain ⟨r,s⟩ := hinge_gauge a b' k
  obtain ⟨e,h⟩ := hinge_loss a
  have o := zero_lt_one.trans_le (e.trans h)
  have x := s (2*exp 2) (by linarith only [e]) (hinge_exp_width p j k g l)
  have y : mesaL b ≤ hingeLoss a * mesaFactor a b d :=
    x.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) o.le)
  have z : mesaB b d ≤ mesaL b := by
    rw [j];exact le_mul_of_one_le_right p.le (by exact_mod_cast k)
  have a' : (1/2:ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · refine max_le y ?_
    rcases le_total q 0 with u'|u'
    · have qp := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1/2:ℝ)^a) u'
      exact (mul_le_of_le_one_right p.le (exp_le_one_iff.mpr qp)).trans (z.trans y)
    rcases le_or_gt 1 (mesaB b d) with w'|w'
    · exact (hinge_price v p g l u' w' n z i).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) o.le)
    have d0 : 1/2 ≤ log 2 := by
      have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
      rw [log_inv] at t
      linarith only [t]
    have q' : q ≤ 2 := by
      change q^2 ≤ (d:ℝ) at l
      nlinarith only [l,g,log_nonpos p.le w'.le,
        mul_le_mul_of_nonneg_left d0 (Nat.cast_nonneg (α:=ℝ) d)]
    have t' := (mul_le_of_le_one_left u' a').trans q'
    have f : 1 ≤ mesaFactor a b d := m.trans (le_max_left _ _)
    exact (mul_le_of_le_one_left (exp_pos _).le w'.le).trans
      ((exp_le_exp.mpr t').trans (h.trans (le_mul_of_one_le_right o.le f)))
  refine max_le (r.trans ((le_max_left _ _).trans
    (le_mul_of_one_le_left (le_trans (zero_le_one.trans u) (le_max_left _ _))
      (one_le_exp (by norm_num))))) ?_
  exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
    (t.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))

/-- Within the quadratic window at the first threshold, the onset
is at q=2^a log d rather than at q=0. -/
theorem hinge_onset (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool)
    (l : (hingeGap b d 2)^2 ≤ d) :
    hingeOnset a b d/(hingeLoss a*mesaDown a) ≤ cliffValue a b d o ∧
      cliffValue a b d o ≤ mesaUp a*exp 1*hingeOnset a b d := by
  obtain ⟨i,j⟩ := hinge_onset_compare v w k l
  obtain ⟨r,t⟩ := mesa_exact v w k o
  have p := (exp_pos _).trans_le (hinge_loss a).2
  have m := (mesa_data a (b:=b) (by omega) k).2.2.2.2.2.2.2
  have y : 1 ≤ mesaFactor a b d := m.trans (le_max_left _ _)
  have q := pos_of_mul_pos_left ((cliff_positive v w k o).trans_le t) (zero_le_one.trans y)
  rw [div_le_iff₀ (mesa_down _)] at r
  rw [div_le_iff₀ (mul_pos p (mesa_down a)),mul_left_comm (cliffValue a b d o),mul_assoc]
  exact ⟨i.trans (mul_le_mul_of_nonneg_left r p.le),t.trans (mul_le_mul_of_nonneg_left j q.le)⟩

end FormalResearch.Discrete.Paths.Fan
