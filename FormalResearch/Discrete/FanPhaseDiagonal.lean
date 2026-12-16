import FormalResearch.Discrete.FanPhaseNecessary

/-!
# A sufficient price when the actual alphabet is the smaller scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

def phaseBill (d : ℕ) (P K : ℝ) := max 1 ((16/P)^d*5^(d-1)*K)

theorem phase_diagonal_power (q : Law V) (H : V → Prop) (hd : 1 ≤ d)
    (hp : 0 < P) (nb : 1 ≤ b) (g : P/(16*b) ≤ q.mass H)
    (size : Fintype.card V ≤ 5*M) (w : phasePrice d a b M P ≤ K) :
    (P^a)^d ≤ phaseBill d P K*finitePower q H d := by
  have n := q.mass_nonneg H
  have y : P^a ≤ (16/P)*((b:ℝ)*P^a)*q.mass H := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp g)
      (pow_nonneg hp.le a)]
  have r : (Fintype.card V:ℝ) ≤ 5*M := by exact_mod_cast size
  have c := (finite_power_floor q H hd).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) r (d-1))
      (finite_power_nn q H d))
  calc
    _ ≤ ((16/P)*((b:ℝ)*P^a)*q.mass H)^d := pow_le_pow_left₀ (by positivity) y _
    _ = ((16/P)*((b:ℝ)*P^a))^d*q.mass H^d := mul_pow _ _ _
    _ ≤ ((16/P)*((b:ℝ)*P^a))^d*((5*(M:ℝ))^(d-1)*finitePower q H d) :=
      mul_le_mul_of_nonneg_left c (by positivity)
    _ = ((16/P)^d*5^(d-1)*phasePrice d a b M P)*finitePower q H d := by
      rw [phasePrice,mul_pow,mul_pow (5:ℝ)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left w (by positivity)).trans (le_max_right _ _))
      (finite_power_nn ..)

theorem phase_diagonal (r : ClusterRows A U W J i j) (hd : 2 ≤ J.card)
    (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ 5*M) (w : phasePrice J.card U.card W.card M P ≤ K) :
    Atomic A p R (max (clusterLargePrice J.card (1/8)) (128*(2*phaseBill J.card P K))) := by
  let Z := clusterZone p R P W.card
  let H := clusterRich p R Z P W.card
  rcases le_total (1+1/8) ((p 1).mass Z+P) with h|h
  · exact enlarge (cluster_large r hd hp e (by norm_num : (0:ℝ)<1/8) le_rfl h)
      (le_max_left _ _)
  have nb : 1 ≤ W.card := card_pos.mpr ⟨i,(cluster_shared r).2⟩
  have g : P/(16*W.card) ≤ (p 0).mass H := cluster_supply nb hp e h
  have m : 0 < (p 0).mass H := (show 0 < P/(16*W.card) by positivity).trans_le g
  have z := phase_diagonal_power (p 0) H (card_pos.mpr r.nonempty) hp nb g size w
  exact enlarge (finite_extend r hp e (fun _ h => h) (le_max_left _ _) z m) (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
