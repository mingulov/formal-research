import FormalResearch.Discrete.FanGameInstance

/-!
# Choosing a balanced finite obstruction at an exact prescribed density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {u v : ℝ}

theorem game_fraction (hp : 0 < P) (pl : P < 1)
    (n : 0 < u) (l : u ≤ P) (low : 2*P-1 < P*u) :
    ∃ m : ℕ, 0 < m ∧ ∃ S : Finset (Fin m),
      0 < (S.card:ℝ)/m ∧ (S.card:ℝ)/m < u ∧ 2*P-1 < P*((S.card:ℝ)/m) := by
  have g : max 0 ((2*P-1)/P) < u := max_lt n ((div_lt_iff₀ hp).mpr (by linarith))
  obtain ⟨v,a,b⟩ := exists_rat_btwn g
  have y : (0:ℝ) < v := (le_max_left _ _).trans_lt a
  have c := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt a)
  have z := v.den_pos
  have t : 0 ≤ v.num := Rat.num_nonneg.mpr (Rat.cast_nonneg (K:=ℝ) |>.mp y.le)
  have w : (v.num.natAbs:ℝ)/v.den = v := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg t,Rat.cast_def]
  have d : v.num.natAbs ≤ (univ : Finset (Fin v.den)).card := by
    rw [card_univ,Fintype.card_fin]
    have r := (div_lt_one (by positivity : (0:ℝ) < v.den)).mp
      (w.trans_lt (b.trans (l.trans_lt pl)))
    exact_mod_cast r.le
  obtain ⟨S,_,s⟩ := exists_subset_card_eq d
  refine ⟨v.den,z,S,?_⟩
  rw [s,w]
  exact ⟨y,b,by linarith only [c]⟩

/-- The high column sees only the bad earlier class (weight h);
a low column sees all other rows and a fraction v of that class. -/
theorem game_parameters (pl : P < 1) (l : u ≤ P)
    (n : 0 < v) (b : v < u) (g : 2*P-1 < P*v) :
    ∃ h β : ℝ, P < h ∧ h < 1 ∧ 0 < β ∧ β < 1 ∧
      β+(1-β)*v < u ∧ 1-h+h*v < P ∧
      β*h+(1-β)*(1-h+h*v) = P ∧
      β = min ((u-v)/2) ((1-P)/2) ∧ h = (1-β-P)/(1-β-(β+(1-β)*v)) := by
  let β := min ((u-v)/2) ((1-P)/2)
  have q : 0 < β := lt_min (by linarith) (by linarith)
  have s : β ≤ (u-v)/2 := min_le_left _ _
  have t : β ≤ (1-P)/2 := min_le_right _ _
  let D := β+(1-β)*v
  have a : D < u := by
    unfold D
    linarith only [s,b,mul_pos q n]
  have e : 0 < 1-β-P := by linarith only [t,pl]
  have j : 0 < 1-β-D := by linarith only [e,a,l]
  let h := (1-β-P)/(1-β-D)
  have x : P < h := by
    unfold h
    rw [lt_div_iff₀ j]
    unfold D
    linarith only [mul_pos (by linarith : 0 < 1-β) (sub_pos.mpr g)]
  have o : h < 1 := (div_lt_one j).mpr (by linarith only [a,l])
  have m : h*(1-β-D) = 1-β-P := div_mul_cancel₀ _ j.ne'
  have r : β*h+(1-β)*(1-h+h*v) = P := by
    unfold D at m
    linarith only [m]
  refine ⟨h,β,x,o,q,by linarith,a,?_,r,rfl,rfl⟩
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 1-β)
  linarith only [r,mul_lt_mul_of_pos_left x q]

end FormalResearch.Discrete.Paths.Fan
