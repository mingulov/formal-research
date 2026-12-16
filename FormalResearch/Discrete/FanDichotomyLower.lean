import FormalResearch.Discrete.FanDichotomyCover

/-!
# The exact two-letter pressure at densities up to one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_degrees (hp : 0 < P) (u : P ≤ 1/2) (n : 0 ≤ β) (g : β ≤ P/2) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ β+(1-2*β)*L = P ∧
      L/P ≤ 1-β*(1-2*P)/P := by
  have b : 0 < 1-2*β := by linarith
  let L := (P-β)/(1-2*β)
  have l : 0 ≤ L := div_nonneg (by linarith) b.le
  have e : β+(1-2*β)*L = P := by
    unfold L
    rw [mul_div_cancel₀ _ b.ne']; ring
  have r : L ≤ P := by
    unfold L
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_left u n]
  refine ⟨L,l,by linarith only [r,u],e,?_⟩
  rw [le_sub_iff_add_le,← add_div,div_le_one hp]
  linarith only [e,mul_le_mul_of_nonneg_left r n]

theorem dichotomy_loss (hp : 0 < P) (u : P ≤ 1/2)
    (n : 0 ≤ L) (w : L/P ≤ 1-β*(1-2*P)/P)
    (cp : 0 < C) (z : 0 ≤ β) (l : C*(β/P^a) = 1/8)
    (v : 1 ≤ C*(β/P^a+(L/P)^b)) :
    (b:ℝ)*(β*(1-2*P)/P) ≤ 2*C := by
  let x := β*(1-2*P)/P
  have g : 0 ≤ x := div_nonneg (mul_nonneg z (by linarith only [u])) hp.le
  have r := div_nonneg n hp.le
  have y : 1 ≤ 2*C*(1-x)^b := by
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r w b) cp.le
    unfold x; linarith only [v,l,s]
  have t := mul_le_mul_of_nonneg_left y (show 0 ≤ 1+(b:ℝ)*x by positivity)
  have k := mul_le_mul_of_nonneg_left (overlap_decay g (r.trans w) b) cp.le
  change (b:ℝ)*x ≤ _
  linarith only [t,k]

theorem dichotomy_lower {k' : I} (hi : i ∈ parents A j) (hw : i ∈ parents A k')
    (hp : 0 < P) (u : P ≤ 1/2) (c : 1 ≤ C) (g : FiniteAt A 2 P C) :
    dichotomyScore (parents A j).card (parents A k').card P ≤ 16*C^2 := by
  let a := (parents A j).card
  let b := (parents A k').card
  have ha : 1 ≤ a := card_pos.mpr ⟨i,hi⟩
  let β := P^a/(8*C)
  have cp := zero_lt_one.trans_le c
  have n : 0 ≤ β := by unfold β; positivity
  have v : β ≤ P/2 := by
    unfold β
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have f := pow_le_pow_of_le_one hp.le (by linarith : P ≤ 1) ha
    rw [pow_one] at f
    linarith only [f,mul_le_mul_of_nonneg_left c hp.le,hp]
  obtain ⟨L,ll,lv,le,w⟩ := dichotomy_degrees hp u n v
  have z := dichotomy_test hi hw hp g n (by linarith) ll lv le
  have m : C*(β/P^a) = 1/8 := by unfold β; field_simp
  have l := dichotomy_loss hp u ll w cp n m z
  have y : (b:ℝ)*(β*(1-2*P)/P) = dichotomyScore a b P/(8*C) := by
    unfold β dichotomyScore
    rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]]
    field_simp
  rw [y,div_le_iff₀ (by positivity)] at l
  change dichotomyScore a b P ≤ _
  linarith only [l]

end FormalResearch.Discrete.Paths.Fan
