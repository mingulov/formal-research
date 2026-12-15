import FormalResearch.Discrete.FanRepeat

/-!
# An exact finite incidence target

Earlier values are uniform letters from a 2m-letter alphabet.
Later values forbid a uniformly chosen m-subset. Every letter has
conditional success 1/2, but distinct tuples have a strict deficit.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

abbrev Letter (m : ℕ) := Fin (2*m)
abbrev Ban (m : ℕ) := Finset (Letter m)

def balanced (m : ℕ) : Law (Ban m) where
  p y := if y ∈ (univ : Ban m).powersetCard m then ((Nat.choose (2*m) m:ℕ):ℝ)⁻¹ else 0
  nn _ := by split <;> positivity
  total := by
    have e : (0:ℝ) < Nat.choose (2*m) m := by exact_mod_cast Nat.choose_pos (by omega)
    rw [sum_ite_mem,univ_inter,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ e.ne'

def ratio (m n : ℕ) : ℝ := Nat.choose (2*m-n) m / (Nat.choose (2*m) m:ℝ)

theorem balanced_mass (m : ℕ) (s : Ban m) :
    (balanced m).mass (fun y => ∀ x ∈ s, x ∉ y) = ratio m s.card := by
  let f (y : Ban m) := ∀ x ∈ s, x ∉ y
  have g : ((univ : Ban m).powersetCard m).filter f = (univ \ s).powersetCard m := by
    ext y
    simp only [f,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨h,b⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun hs => b x hs hx⟩,h⟩
    · rintro ⟨h,b⟩
      exact ⟨b,fun x hs hx => (mem_sdiff.mp (h hx)).2 hs⟩
  have v (y : Ban m) : (balanced m).p y * (if f y then 1 else 0) =
      if y ∈ (univ \ s).powersetCard m then ((Nat.choose (2*m) m:ℕ):ℝ)⁻¹ else 0 := by
    rw [← g]
    by_cases h : f y <;> simp [h,balanced]
  change (balanced m).mass f = _
  unfold Law.mass Law.av
  trans ∑ y : Ban m, if y ∈ (univ \ s).powersetCard m then ((Nat.choose (2*m) m:ℕ):ℝ)⁻¹ else 0
  · apply sum_congr rfl
    intro y _
    by_cases h : f y <;> simpa only [h,↓reduceIte] using v y
  rw [sum_ite_mem,univ_inter,sum_const,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,nsmul_eq_mul,← div_eq_mul_inv]
  rfl

theorem ratio_step {m n : ℕ} (h : n < m) :
    ratio m (n+1) * (2*(m:ℝ)-n) = ratio m n * ((m:ℝ)-n) := by
  have g := Nat.choose_mul_succ_eq (2*m-(n+1)) m
  rw [show 2*m-(n+1)+1 = 2*m-n by omega,show 2*m-n-m = m-n by omega] at g
  have k := congrArg (Nat.cast (R:=ℝ)) g
  simp only [Nat.cast_mul,Nat.cast_sub (show n ≤ 2*m by omega),Nat.cast_sub h.le,Nat.cast_ofNat] at k
  rw [ratio,ratio,div_mul_eq_mul_div,div_mul_eq_mul_div,k]

theorem ratio_zero (m : ℕ) : ratio m 0 = 1 := by
  have e : (0:ℝ) < Nat.choose (2*m) m := by exact_mod_cast Nat.choose_pos (by omega)
  exact div_self e.ne'

theorem ratio_one {m : ℕ} (h : 0 < m) : ratio m 1 = 1/2 := by
  have g := ratio_step h
  rw [ratio_zero] at g
  have n : (0:ℝ) < m := by exact_mod_cast h
  apply mul_right_cancel₀ n.ne'
  push_cast at g
  linarith

def shortfall (m : ℕ) : ℝ := 1/(2*(m:ℝ))

theorem shortfall_pos {m : ℕ} (h : 0 < m) : 0 < shortfall m := by
  unfold shortfall
  positivity

theorem shortfall_half {m : ℕ} (h : 0 < m) : shortfall m ≤ 1/2 := by
  unfold shortfall
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith [(show (1:ℝ) ≤ m by exact_mod_cast h)])

theorem ratio_le {m n : ℕ} (h : n ≤ m) : ratio m n ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => simp [ratio_zero]
  | succ n ih =>
    have t : (n:ℝ) < m := by exact_mod_cast h
    have e : 0 < 2*(m:ℝ)-n := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    apply le_of_mul_le_mul_right _ e
    rw [ratio_step h,pow_succ,mul_assoc]
    exact mul_le_mul (ih (Nat.le_of_succ_le h)) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      (by linarith) (by positivity)

theorem ratio_gap {m n : ℕ} (a : 2 ≤ n) (h : n ≤ m) :
    ratio m n ≤ (1-shortfall m)*(1/2:ℝ)^n := by
  obtain _|n := n
  · omega
  have t : (n:ℝ) < m := by exact_mod_cast h
  have w : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have e : 0 < 2*(m:ℝ)-n := by linarith
  have c : (m:ℝ)-n ≤ (1-shortfall m) * ((1/2)*(2*(m:ℝ)-n)) := by
    have f : shortfall m * (2*(m:ℝ)) = 1 :=
      div_mul_cancel₀ _ (show (2:ℝ)*m ≠ 0 by linarith)
    nlinarith only [w,f,mul_nonneg (shortfall_pos (show 0 < m by omega)).le
      (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_of_mul_le_mul_right _ e
  rw [ratio_step h,pow_succ]
  refine (mul_le_mul (ratio_le (Nat.le_of_succ_le h)) c (by linarith) (by positivity)).trans_eq ?_
  ring

end FormalResearch.Discrete.Paths.Fan
