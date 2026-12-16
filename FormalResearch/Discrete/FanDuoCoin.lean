import FormalResearch.Discrete.FanDuoFree

/-!
# Calibrating a binary equality relation

The rare earlier and common later probabilities are independent.
A nonzero scale below one half lets the high row contribute exactly
the required amount without competing for the low letter.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

def duoEquality (z : Fin 2 → Bool) := z 0 = z 1

theorem duo_calibration (p : 0 < x) (t : x < q) (l : q < 1) :
    ∃ P : ℝ, 0 < P ∧ P < 1/2 ∧ 2*P*q*(1-x) = q-x := by
  have g := p.trans t
  have y := sub_pos.mpr (t.trans l)
  have f := sub_pos.mpr t
  refine ⟨(q-x)/(2*q*(1-x)),by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_of_lt_one_right p l]
  field_simp

theorem duo_rows (a : Fin 2 → Law Bool) :
    rowMass a duoEquality = (a 0).p := by
  funext i
  exact Law.mass_single (a 0) i

theorem duo_coins (p : 0 < x) (t : x < q) (l : q < 1) :
    ∃ (a : Fin 2 → Law Bool) (P : ℝ), 0 < P ∧ P < 1 ∧ Paths.density a duoEquality = P ∧
      ∀ j, 2 ≤ j → starMass j a duoEquality = min 1 (1-x+q^j) := by
  obtain ⟨P,h,b,f⟩ := duo_calibration p t l
  let A := P*(1-x)
  let B := P*q
  have z := p.trans t
  have g := sub_pos.mpr (t.trans l)
  have ak : A < P := mul_lt_of_lt_one_right h (by linarith)
  have bk : B < P := mul_lt_of_lt_one_right h l
  have i : A ≤ 1 := by linarith
  have u : 0 ≤ 1-B := by linarith
  have v : 1-B ≤ 1 := sub_le_self _ (mul_pos h z).le
  let a := sides (coin A (mul_pos h g).le i) (coin (1-B) u v)
  have a₁ : (a 1).p true = A := rfl
  have a₀ : (a 1).p false = 1-A := rfl
  have b₁ : (a 0).p true = 1-B := rfl
  have b₀ : (a 0).p false = B := by change 1-(1-B) = B; ring
  have e : Paths.density a duoEquality = P := by
    rw [← row_mean]
    change (a 1).av (rowMass a duoEquality) = P
    rw [duo_rows,Law.av,Fintype.sum_bool,a₁,a₀,b₁,b₀]
    unfold A B
    linarith only [congrArg (fun y : ℝ => P*y) f]
  have w : P < 1 := by linarith
  refine ⟨a,P,h,w,e,?_⟩
  intro j hj
  have r : Dedicated a duoEquality P := by
    refine ⟨fun _ => rfl,?_⟩
    intro i
    rw [tagRatio,duo_rows,mul_comm]
    exact (le_div_iff₀ h).mp (min_le_right _ _)
  rw [bill_exact hj h w e r,Fintype.sum_bool]
  simp only [tagBill,tagWeight,tagRatio,duo_rows,a₀,a₁,b₀,b₁,
    min_eq_right ((div_le_one h).mpr ak.le),min_eq_right ((div_le_one h).mpr bk.le),
    min_eq_left ((one_le_div h).mpr (by linarith : P ≤ 1-B)),
    min_eq_left ((one_le_div h).mpr (by linarith : P ≤ 1-A)),one_pow,mul_one,one_mul]
  rw [show A/P = 1-x by unfold A; field_simp,show B/P=q by unfold B; field_simp]

end FormalResearch.Discrete.Paths.Fan
