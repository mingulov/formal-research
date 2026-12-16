import FormalResearch.Discrete.FanApertureNecessary

/-!
# Paying the score with one column at every active row
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem aperture_low (s : ClusterRows A U W J i j) (len : J.card = d)
    (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ n) (kc : 1 ≤ K) (u : (W.card:ℝ)*n*P^U.card ≤ K) :
    Spread A p R (exp (3+((d:ℝ)+1)*(9*K/P))) := by
  have b : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared s).2⟩
  obtain ⟨v,_,x,z⟩ := aperture_column hp e size b (le_refl 1) u
  simp only [Nat.cast_one,one_mul,mul_one] at x z
  have nk := zero_le_one.trans kc
  refine spread_column s hp e (by positivity) (by positivity) x z ?_
  have t : (U.card:ℝ)+W.card+1 ≤ 3*W.card := by
    exact_mod_cast (show U.card+W.card+1 ≤ 3*W.card by have := s.size; omega)
  rw [len,← mul_div_assoc,mul_one]
  exact add_le_add_left ((div_le_iff₀ (by positivity : 0 < (W.card:ℝ))).mpr t) _

theorem aperture_long (hp : 0 < P) (pl : P < 1) (na : 1 ≤ a) (s : a ≤ b)
    (u : (a:ℝ)*n*P^a ≤ K) : (b:ℝ)*n*P^b ≤ K/(1-P) := by
  have l := sub_pos.mpr pl
  have t := overlap_decay l.le (by linarith only [hp]) (b-a)
  rw [sub_sub_cancel] at t
  have m : (1:ℝ) ≤ a := by exact_mod_cast na
  have k : (b:ℝ)*(1-P)*P^(b-a) ≤ a := by
    have z := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) a)
    rw [Nat.cast_sub s] at z
    have d : (b:ℝ)*(1-P) ≤ (a:ℝ)*(1+((b:ℝ)-a)*(1-P)) := by
      nlinarith only [mul_le_mul_of_nonneg_right m
        (mul_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast s)) l.le),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hp.le]
    exact (mul_le_mul_of_nonneg_right d (pow_nonneg hp.le _)).trans
      (by simpa [mul_assoc] using z)
  rw [le_div_iff₀ l]
  have w := mul_le_mul_of_nonneg_right k (show 0 ≤ (n:ℝ)*P^a by positivity)
  rw [show P^b = P^(b-a)*P^a by rw [← pow_add,Nat.sub_add_cancel s]]
  linarith only [w,u]

theorem aperture_slack (na : 1 ≤ a) (nk : 1 ≤ k) :
    1/((k:ℝ)*a) ≤ 1/(k:ℝ) ∧ (a:ℝ)*(1/((k:ℝ)*a)) ≤ 1 := by
  constructor
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast na))
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast nk)

end FormalResearch.Discrete.Paths.Fan
