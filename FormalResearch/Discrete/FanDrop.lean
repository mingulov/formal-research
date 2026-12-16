import FormalResearch.Discrete.FanRare

/-!
# The two-scale lower construction

Split the expected number of missing incidences across center
and tip failures. Charge the nontrivial part by the mixed pins.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem late_drop (hp : 0 < P) (pl : P < 1) (hη : 0 < η) (h : η ≤ 1/2)
    (small : missing s d P ≤ η^2) {z : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 1)
    (t : (d:ℝ)*(1-z) = η) :
    η*(1-2*η) ≤ 1-(z/P^s)^d := by
  have g : 1-P^(s*d) ≤ missing s d P := by
    simpa only [missing,Nat.cast_mul] using (at_least_one_trial (s*d) hp.le pl.le).2
  have l := (at_least_one_trial d z₀ z₁).1
  rw [t] at l
  have e : η*(1-2*η) ≤ P^(s*d)-z^d := by linarith only [g,l,small]
  rw [div_pow,← pow_mul,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  have q : 0 ≤ η*(1-2*η) := mul_nonneg hη.le (by linarith)
  have f := mul_le_of_le_one_right q (pow_le_one₀ (n:=s*d) hp.le pl.le)
  linarith only [e,f]

theorem total_drop (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/2) (small : missing s d P ≤ η^2) :
    missing s d P*(1-3*η) ≤ 1-P^s*inversePrice s d P := by
  obtain ⟨w,z,a,b,c,k,e,u,v⟩ := rare_parameters hs hd pl hη h small
  have g := (or_floor hs hd hp pl a b c k e).2
  have t := (at_least_one_trial s a b).1
  rw [v] at t
  have f := late_drop hp pl hη h small c k u
  have n := (miss_bounds hs hd pl).1.trans_le (miss_bounds hs hd pl).2.1
  have m : missing s d P/η ≤ η := (div_le_iff₀ hη).mpr (by linarith)
  have r : missing s d P/η*(1-η) ≤ 1-w^s :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left m 1) (by positivity : 0 ≤ missing s d P/η)).trans t
  calc
    _ ≤ missing s d P*((1-η)*(1-2*η)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η]) n.le
    _ = missing s d P/η*(1-η)*(η*(1-2*η)) := by field_simp
    _ ≤ (1-w^s)*(1-(z/P^s)^d) := mul_le_mul r f (mul_nonneg hη.le (by linarith))
      (sub_nonneg.mpr (pow_le_one₀ a b))
    _ ≤ _ := by unfold inversePrice; linarith only [g]

theorem first_order (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1/2) (small : missing s d P ≤ η^2) :
    principal s d P*(1-6*η) ≤ 1-inversePrice s d P ∧
      1-inversePrice s d P ≤ principal s d P := by
  refine ⟨?_,inverse_small hs hd hp pl⟩
  have g := total_drop hs hd hp pl hη h small
  have b := (at_least_one_trial s hp.le pl.le).2
  have c := mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ (n:=s) hp.le pl.le))
    (inverse_bounds hs hd hp pl).2
  have t := mul_le_mul_of_nonneg_right (miss_bounds hs hd pl).2.2 hη.le
  have e : principal s d P = missing s d P-s*(1-P) := by unfold principal missing; ring
  linarith only [b,c,g,t,e]

end FormalResearch.Discrete.Paths.Fan
