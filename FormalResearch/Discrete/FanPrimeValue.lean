import FormalResearch.Discrete.FanPrimeCover

/-!
# The contrast has a new prime at each degree

The normalizing constants are sharp separately on both probes.
Odd exponents occur in the denominator of their price ratio,
even ones in the numerator.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem ratio_value (δ : Bool) (h : 2 ≤ d) :
    pointPrice (starCopies 1 d) ratioLaws (ratioRule δ) = (ratioOffer δ d)⁻¹ := by
  have v := Fan.one_copy (show 0 < d by omega)
  have x := star_copy_value h (by norm_num) (by norm_num) (ratio_density δ)
  have w := x.2.2 1
  have b := (ratio_offer_range δ h).1
  rw [pointPrice_eq w]
  apply le_antisymm
  · apply (w _).mp
    apply star_prepaid v (by norm_num) (by norm_num) b (ratio_density δ)
    have z := ratio_pack δ (J:=children (starCopies 1 d) (.inl 0)) (by rw [copies_active]; exact h)
    rw [copies_active] at z
    exact z
  have g := ratio_cover δ v ((w _).mpr le_rfl)
  rw [copies_active] at g
  exact (inv_le_iff_one_le_mul₀ b).mpr g

theorem ratio_quotient (h : 2 ≤ d) :
    (ratioOffer false d)⁻¹ / (ratioOffer true d)⁻¹ = (contrastNum d:ℝ) / contrastDen d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [ratioOffer,contrastNum,contrastDen,plusTerm,if_true,Bool.false_eq_true,if_false,
    show 2*(2+i)-2=2+2*i by omega,show 2*(2+i)-1=3+2*i by omega]
  push_cast
  rw [inv_div_inv]
  simp only [pow_add,pow_mul,div_pow]
  norm_num
  field_simp
  ring

theorem ratio_profile (g : DisjointStars D) (b : largestBranch D ≤ m) :
    pointPrice D ratioLaws (ratioRule false) / pointPrice D ratioLaws (ratioRule true) =
      exactReading contrastNum contrastDen (degreeCount D) (m+1) := by
  rw [forest_price g b (by norm_num) (by norm_num) (ratio_density false),
    forest_price g b (by norm_num) (by norm_num) (ratio_density true),← exp_sub,← sum_sub_distrib]
  simp only [← mul_sub]
  apply exp_profile
  · intro j q
    simp [degreeTax,q.not_ge]
  intro j t
  have v := star_price_ratio t (by norm_num) (by norm_num) (ratio_density false)
    (ratio_density true) 1
  rw [Nat.cast_one,one_mul] at v
  rw [degreeTax,degreeTax,if_pos t,if_pos t,← v,ratio_value _ t,ratio_value _ t,ratio_quotient t]
end FormalResearch.Discrete.Paths.Fan
