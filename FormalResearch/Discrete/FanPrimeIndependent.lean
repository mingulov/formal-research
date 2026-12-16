import FormalResearch.Discrete.FanPrimeFresh

/-!
# Exact factor readings with one new prime

Cross-multiply before peeling off a largest degree. The
new prime in its denominator cannot appear at any lower
degree or in its own numerator.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

def PrimeLadder (A B : ℕ → ℕ) :=
  (∀ j, 2 ≤ j → 0 < A j ∧ 0 < B j) ∧
  ∀ j, 2 ≤ j → ∃ p : ℕ, p.Prime ∧ p ∣ B j ∧
    (∀ i, 2 ≤ i → i ≤ j → ¬p ∣ A i) ∧ (∀ i, 2 ≤ i → i < j → ¬p ∣ B i)

def tokenProduct (A v : ℕ → ℕ) (n : ℕ) := ∏ j ∈ Ico 2 n, A j ^ v j

theorem token_succ (A v : ℕ → ℕ) (h : 2 ≤ n) :
    tokenProduct A v (n+1) = tokenProduct A v n * A n ^ v n :=
  prod_Ico_succ_top h _

theorem token_pos {A : ℕ → ℕ} (h : ∀ i, 2 ≤ i → 0 < A i) (v : ℕ → ℕ) (n : ℕ) :
    0 < tokenProduct A v n :=
  prod_pos fun i t => pow_pos (h i (mem_Ico.mp t).1) _

theorem token_coprime (hp : p.Prime) {A : ℕ → ℕ} (v : ℕ → ℕ)
    (e : ∀ i, 2 ≤ i → i < n → ¬p ∣ A i) : ¬p ∣ tokenProduct A v n := by
  have t : ∀ T : Finset ℕ, T ⊆ Ico 2 n → ¬p ∣ ∏ j ∈ T, A j ^ v j := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert j S g ih =>
      intro h
      rw [prod_insert g]
      obtain ⟨a,b⟩ := mem_Ico.mp (h (mem_insert_self _ _))
      exact hp.not_dvd_mul (fun d => e j a b (hp.dvd_of_dvd_pow d))
        (ih ((subset_insert _ _).trans h))
  exact t _ (Subset.refl _)

theorem one_power (u : 0 < b) (h : p ∣ b) (x : ¬p ∣ a) (e : b^j*a = b^k*c) : k ≤ j := by
  by_contra! r
  obtain ⟨i,t⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  rw [t,add_assoc,pow_add,mul_assoc] at e
  have d := Nat.mul_left_cancel (pow_pos u j) e
  exact x (d.symm ▸ dvd_mul_of_dvd_left (dvd_trans h (dvd_pow_self _ (by omega : 1+i ≠ 0))) _)

theorem token_last {A B v w : ℕ → ℕ} (s : PrimeLadder A B) (h : 2 ≤ n)
    (f : tokenProduct A v (n+1) * tokenProduct B w (n+1) =
      tokenProduct A w (n+1) * tokenProduct B v (n+1)) : v n = w n := by
  obtain ⟨p,hp,c,d,e⟩ := s.2 n h
  have u (v w : ℕ → ℕ) : ¬p ∣ tokenProduct A v (n+1) * tokenProduct B w n :=
    hp.not_dvd_mul (token_coprime hp v fun i a b => d i a (by omega)) (token_coprime hp w e)
  rw [token_succ B w h,token_succ B v h] at f
  have g : B n ^ w n * (tokenProduct A v (n+1) * tokenProduct B w n) =
      B n ^ v n * (tokenProduct A w (n+1) * tokenProduct B v n) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using f
  exact le_antisymm (one_power (s.1 _ h).2 c (u v w) g)
    (one_power (s.1 _ h).2 c (u w v) g.symm)
end FormalResearch.Discrete.Paths.Fan
