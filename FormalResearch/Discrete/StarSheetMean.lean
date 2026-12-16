import FormalResearch.Discrete.StarPlacement

/-!
# A lower edge bound in expectation

Integrate the ID collision cost once per edge. There is no
restriction on the deterministic phase responses.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


def paletteSplit (r q : ℕ) (J : Type) :
    (Fin r → J) × (Fin r → Fin q → Duo) ≃ (Fin r → Token q J) where
  toFun p := paint p.1 p.2
  invFun v := (fun i => (v i).1,fun i => (v i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {W : Type} [Readout W k J] [Fintype J] [Nonempty J]

theorem injective_ids (J : Type) [Fintype J] [Nonempty J] (r : ℕ) :
    1 - (r:ℝ)*r/Fintype.card J ≤ (uniform (Fin r → J)).mass Function.Injective := by
  let u := uniform (Fin r → J)
  let A (e : Fin r × Fin r) (x : Fin r → J) := e.1 ≠ e.2 ∧ x e.1 = x e.2
  have pair (e : Fin r × Fin r) : u.mass (A e) ≤ (Fintype.card J:ℝ)⁻¹ := by
    by_cases h : e.1 = e.2
    · rw [u.mass_empty (fun _ hx => hx.1 h)]; positivity
    exact (u.mass_le fun x hx => hx.2).trans_eq (shadow_coincide e.1 e.2 h)
  have ex : 1 ≤ u.mass Function.Injective + u.mass (fun x => ∃ j, A j x) := by
    unfold Law.mass
    rw [← Law.av_add]
    conv_lhs => rw [← u.av_const 1]
    apply u.av_le
    intro x
    by_cases h : Function.Injective x
    · simp only [h,↓reduceIte]
      split <;> norm_num
    have e : ∃ j, A j x := by
      by_contra! no
      exact h (fun i j he => by_contra fun neq => no (i,j) ⟨neq,he⟩)
    simp only [h,e,↓reduceIte]
    norm_num
  have b := (u.mass_any A).trans (sum_le_sum (fun j _ => pair j))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at b
  rw [div_eq_mul_inv]
  change 1 - _ ≤ u.mass _
  linarith

theorem sheet_mean (hr : r = k+3) (T : Fin q → W) :
    (1-(r:ℝ)*r/Fintype.card J)*(tax r/9^q) ≤
      (uniform (Atlas k J)).av (fun σ => edgeD r (sheet σ T)) := by
  let z := uniform (Atlas k J)
  let u := uniform (Fin r → J)
  let v := uniform (Fin r → Fin q → Duo)
  let b := tax r / 9^q
  let hit (σ : Atlas k J) (x : Fin r → J) (y : Fin r → Fin q → Duo) :=
    paint x y ∈ ordered r (sheet σ T)
  have e (σ : Atlas k J) : edgeD r (sheet σ T) =
      u.av (fun x => v.mass (hit σ x)) := by
    have hg (S) (hs : S ∈ sheet σ T) : S.card = r := (sheet_uniform σ T S hs).trans hr.symm
    have t := mass_uniform (fun x => x ∈ ordered r (sheet σ T))
    rw [← uniform_equiv (paletteSplit r q J),Law.mass_map,← independent_uniform,
      Law.independent_mass,Fintype.card_coe,Fintype.card_fun (α:=Fin r),
      Fintype.card_fin,Nat.cast_pow] at t
    rw [edgeD,← ordered_card hg]
    exact t.symm
  have bpos : 0 ≤ b := div_nonneg (tax_pos r).le (by positivity)
  simp_rw [e]
  rw [Law.av_comm _ _ (fun σ x => v.mass (hit σ x))]
  refine (mul_le_mul_of_nonneg_right (injective_ids J r) bpos).trans ?_
  rw [mul_comm,Law.mass,← Law.av_scale]
  apply Law.av_le
  intro x
  by_cases h : Function.Injective x
  · unfold b
    rw [if_pos h,mul_one,← charted_order hr T h,← independent_uniform,Law.independent_mass]
  rw [if_neg h,mul_zero]
  exact sum_nonneg fun σ _ => mul_nonneg (z.nn _) (v.mass_nonneg _)

end FormalResearch.Discrete.Tight.Star
