import FormalResearch.Discrete.FanORCover

/-!
# Binary lower witnesses at exactly the requested density

The same pair of binary laws gives both constraints. No law at
the infimum is assumed to exist.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


theorem price_from_test (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {b : ℝ} (t : ∀ C, AtDensity (biclique s d) P C → P^s ≤ C*b) :
    P^s * (priceAt s d P)⁻¹ ≤ b := by
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have a : AtDensity (biclique s d) P (loss d) := by
    intro W _ q F e
    simpa only [j] using at_density (rect_upper r (by omega)) hp q F e
  have v := (pow_pos hp s).trans_le (t _ a)
  have bp := pos_of_mul_pos_right v (zero_le_one.trans (loss_ge hd))
  have g : P^s / b ≤ priceAt s d P :=
    le_csInf ⟨_,a⟩ (fun C h => (div_le_iff₀ bp).mpr (t C h))
  rw [div_le_iff₀ bp,mul_comm (priceAt s d P)] at g
  exact (mul_inv_le_iff₀ (zero_lt_one.trans_le (generic_price hs hd hp pl).1)).mpr g

theorem or_floor (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    {w z : ℝ} (w₀ : 0 ≤ w) (w₁ : w ≤ 1) (z₀ : 0 ≤ z) (z₁ : z ≤ 1)
    (e : w+(1-w)*z=P) :
    P^s * (priceAt s d P)⁻¹ ≤ w^s + P^s * (z/P^s)^d ∧
    P^s * (priceAt s d P)⁻¹ ≤ w^s + (1-w^s) * (z/P^s)^d := by
  let a := coin w w₀ w₁
  let b := coin z z₀ z₁
  have t : Paths.density (sides a b) binary = P := by
    rw [side_density,coin_density]
    exact e
  obtain ⟨U,J,r,u,j⟩ := biclique_spec hs hd
  have bound (C : ℝ) (g : AtDensity (biclique s d) P C) :=
    or_covers (U:=U) (J:=J) (fun i hi => by rw [r.2.2,if_pos hi]) r.2.1 hp t (g _ _ t)
  simp only [u,j,show a.p true = w from rfl,show b.p true = z from rfl] at bound
  exact ⟨price_from_test hs hd hp pl (fun C g => (bound C g).1),
    price_from_test hs hd hp pl (fun C g => (bound C g).2)⟩

end FormalResearch.Discrete.Paths.Fan
