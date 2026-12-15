import FormalResearch.Discrete.FanLine

/-!
# Rare-failure estimates

The probability of at least one failure in n independent trials
differs from the union bound by at most its square. We will apply
this at two different scales.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def missing (s d : ℕ) (P : ℝ) := (s:ℝ)*d*(1-P)
def principal (s d : ℕ) (P : ℝ) := (s:ℝ)*((d:ℝ)-1)*(1-P)

theorem at_least_one_trial (n : ℕ) (hx : 0 ≤ x) (h : x ≤ 1) :
    (n:ℝ)*(1-x)*(1-n*(1-x)) ≤ 1-x^n ∧ 1-x^n ≤ n*(1-x) := by
  have g := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) n
  rw [add_sub_cancel] at g
  have u := one_add_mul_le_pow (show -2 ≤ 1-x by linarith) n
  have z : (1+n*(1-x))*x^n ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right u (pow_nonneg hx n)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hx) (by nlinarith [sq_nonneg (1-x)])
  have w := mul_le_mul_of_nonneg_left g
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h))
  constructor <;> linarith only [g,z,w]

theorem miss_bounds (hs : 1 ≤ s) (hd : 2 ≤ d) (pl : P < 1) :
    0 < principal s d P ∧ principal s d P ≤ missing s d P ∧
      missing s d P ≤ 2*principal s d P := by
  have d₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have a : (1:ℝ) < d := by linarith
  have b := sub_pos.mpr pl
  have u := mul_nonneg (Nat.cast_nonneg s) b.le
  unfold missing principal
  refine ⟨mul_pos (mul_pos (by positivity) (sub_pos.mpr a)) b,?_,?_⟩
  · linarith only [u]
  linarith only [mul_le_mul_of_nonneg_right d₂ u]

theorem inverse_small (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    1-inversePrice s d P ≤ principal s d P := by
  have g := (at_least_one_trial (s*(d-1)) hp.le pl.le).2
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at g
  exact (sub_le_sub_left (dense_upper hs hd hp pl) _).trans g

theorem rare_parameters (hs : 1 ≤ s) (hd : 2 ≤ d) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/2) (small : missing s d P ≤ η^2) :
    ∃ w z : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ w+(1-w)*z=P ∧
      d*(1-z)=η ∧ s*(1-w)=missing s d P/η := by
  let v := (d:ℝ)*(1-P)/η
  have b := sub_pos.mpr pl
  have p : 0 < v := by unfold v; positivity
  have e : (s:ℝ)*v = missing s d P/η := by unfold v missing; ring
  have u : (s:ℝ)*v ≤ η := e.le.trans ((div_le_iff₀ hη).mpr (by linarith))
  have g : v ≤ 1 := (le_mul_of_one_le_left p.le (by exact_mod_cast hs : (1:ℝ) ≤ s)).trans
    (u.trans (by linarith))
  have j : η/d ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])
  refine ⟨1-v,1-η/d,by linarith,by linarith,by linarith,sub_le_self _ (by positivity),?_,?_,?_⟩
  · unfold v
    field_simp
    ring
  · rw [sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
  rw [sub_sub_cancel,e]

end FormalResearch.Discrete.Paths.Fan
