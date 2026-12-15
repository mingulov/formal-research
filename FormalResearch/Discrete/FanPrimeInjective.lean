import FormalResearch.Discrete.FanPrimeIndependent

/-!
# One exact rational determines the whole profile

No branch cutoff is built into the observation. The proof
uses a finite cutoff only to compare two specified profiles.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

def exactReading (A B v : ℕ → ℕ) (n : ℕ) :=
  ∏ j ∈ Ico 2 n, ((A j:ℝ)/(B j:ℝ))^v j

theorem reading_ratio (A B v : ℕ → ℕ) (n : ℕ) :
    exactReading A B v n = (tokenProduct A v n:ℝ)/(tokenProduct B v n:ℝ) := by
  simp only [exactReading,tokenProduct,Nat.cast_prod,Nat.cast_pow,div_pow,prod_div_distrib]

theorem reading_last {A B v w : ℕ → ℕ} (s : PrimeLadder A B) (h : 2 ≤ n)
    (f : exactReading A B v (n+1) = exactReading A B w (n+1)) : v n = w n := by
  have t (v : ℕ → ℕ) : (tokenProduct B v (n+1):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (token_pos (fun _ q => (s.1 _ q).2) _ _).ne'
  rw [reading_ratio,reading_ratio,div_eq_div_iff (t v) (t w)] at f
  apply token_last s h
  exact_mod_cast f

theorem reading_injective {A B v w : ℕ → ℕ} (s : PrimeLadder A B)
    (f : exactReading A B v n = exactReading A B w n) :
    ∀ j, 2 ≤ j → j < n → v j = w j := by
  induction n with
  | zero => intro j h e; omega
  | succ n ih =>
    intro i a b
    have l : 2 ≤ n := by omega
    have r := reading_last s l f
    rcases (show i ≤ n by omega).eq_or_lt with q|q
    · rwa [q]
    apply ih _ _ a q
    unfold exactReading at *
    rw [prod_Ico_succ_top l,prod_Ico_succ_top l,r] at f
    have h := (s.1 n l).1
    have g := (s.1 n l).2
    exact mul_right_cancel₀ (by positivity) f

def forkNum (j : ℕ) := 3^(j+1)
def forkDen (j : ℕ) := 2*plusTerm j

theorem fork_ladder : PrimeLadder forkNum forkDen := by
  refine ⟨fun j _ => ⟨by unfold forkNum; positivity,Nat.mul_pos (by decide) (plus_pos _)⟩,?_⟩
  intro j u
  obtain ⟨p,hp,w,v,q⟩ := plus_primitive j (by omega)
  refine ⟨p,hp,dvd_mul_of_dvd_right v _,?_,?_⟩
  · intro i _ _ d
    have t := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow d)
    omega
  intro i e t
  exact hp.not_dvd_mul (fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
    (q i (by omega) t)

def contrastNum (j : ℕ) := 3*plusTerm (2*j-2)
def contrastDen (j : ℕ) := plusTerm (2*j-1)

theorem contrast_ladder : PrimeLadder contrastNum contrastDen := by
  refine ⟨fun _ _ => ⟨Nat.mul_pos (by decide) (plus_pos _),plus_pos _⟩,?_⟩
  intro j u
  obtain ⟨p,hp,w,v,q⟩ := plus_primitive (2*j-1) (by omega)
  refine ⟨p,hp,v,?_,?_⟩
  · intro i e t
    exact hp.not_dvd_mul (fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega)
      (q _ (by omega) (by omega))
  intro i e t
  exact q _ (by omega) (by omega)
end FormalResearch.Discrete.Paths.Fan
