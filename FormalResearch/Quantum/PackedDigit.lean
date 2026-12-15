import FormalResearch.Quantum.SixTriangle

/-!
# Packed homogeneous certificate arithmetic

A kernel proof of the signed digit criterion. Only the integer\ncode and its weightSum and degree bounds are computed; the formal list\nof monomials is existential and need never be materialized.
-/

namespace FormalResearch.Quantum.Renyi.Lower.Six


abbrev Words := List (ℕ × ℤ)

def nested (b : ℤ) : ℕ → ℤ → Bool
  | 0, n => n == 0
  | k+1, n => decide (2*(n%b) < b) && nested b k (n/b)

def code (b : ℤ) (l : Words) := (l.map (fun x => x.2*b^x.1)).sum
def weightSum (l : Words) := (l.map (fun x => |x.2|)).sum
noncomputable def reading (f : ℕ → ℝ) (l : Words) := (l.map (fun x => x.2*f x.1)).sum

def strip : Words → Words
  | [] => []
  | (0,_)::l => strip l
  | (i+1,c)::l => (i,c)::strip l

def low : Words → ℤ
  | [] => 0
  | (0,c)::l => c+low l
  | (_+1,_)::l => low l

theorem strip_code (b : ℤ) (l : Words) : code b l = low l + code b (strip l)*b := by
  induction l with
  | nil => simp [code,low,strip]
  | cons x l ih =>
    obtain ⟨_|i,c⟩ := x
    · simp [code,low,strip] at ih ⊢
      linarith
    · simp [code,low,strip,pow_succ] at ih ⊢
      linarith

theorem strip_reading (f : ℕ → ℝ) (l : Words) :
    reading f l = low l*f 0 + reading (fun i => f (i+1)) (strip l) := by
  induction l with
  | nil => simp [reading,low,strip]
  | cons x l ih =>
    obtain ⟨_|i,c⟩ := x
    · simp [reading,low,strip] at ih ⊢
      linarith
    · simp [reading,low,strip] at ih ⊢
      linarith

theorem weightSum_positive (l : Words) : 0 ≤ weightSum l := by
  unfold weightSum
  apply List.sum_nonneg
  intro a h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact abs_nonneg _

theorem low_weightSum (l : Words) : |low l| + weightSum (strip l) ≤ weightSum l := by
  induction l with
  | nil => simp [weightSum,low,strip]
  | cons x l ih =>
    obtain ⟨_|i,c⟩ := x
    · simp only [low,strip,weightSum,List.map_cons,List.sum_cons] at ih ⊢
      linarith [abs_add_le c (low l)]
    · simp only [low,strip,weightSum,List.map_cons,List.sum_cons] at ih ⊢
      linarith

theorem strip_bound {n : ℕ} (l : Words) (h : ∀ x ∈ l, x.1 < n+1) :
    ∀ x ∈ strip l, x.1 < n := by
  induction l with
  | nil => simp [strip]
  | cons x l ih =>
    obtain ⟨_|i,c⟩ := x
    · simp only [strip,List.forall_mem_cons] at h ⊢
      apply ih h.2
    · simp only [strip,List.forall_mem_cons] at h ⊢
      exact ⟨Nat.lt_of_succ_lt_succ h.1, ih h.2⟩


theorem low_valid {b n : ℤ} (hb : 0 < b) (hu : 2*|n| < b) (a : 2*(n%b) < b) :
    0 ≤ n ∧ n < b := by
  by_cases neg : n < 0
  · rw [abs_of_neg neg] at hu
    have e : (n + 1*b)%b = n+b := Int.emod_eq_of_lt (by omega) (by omega) |>.trans (by ring)
    rw [Int.add_mul_emod_self_right] at e
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ n)] at hu
    omega

theorem nested_reading {b : ℤ} {n : ℕ} (hb : 0 < b) (l : Words)
    (a : ∀ x ∈ l, x.1 < n) (u : 2*weightSum l < b) (z : nested b n (code b l))
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ reading f l := by
  induction n generalizing f l with
  | zero =>
    cases l with
    | nil => simp [reading]
    | cons x l => exact False.elim (Nat.not_lt_zero _ (a x List.mem_cons_self))
  | succ n ih =>
    rw [nested,Bool.and_eq_true,decide_eq_true_eq,strip_code,
      Int.add_mul_emod_self_right,Int.add_mul_ediv_right _ _ hb.ne'] at z
    have g := low_weightSum l
    have h := low_valid hb (show 2*|low l| < b by linarith [weightSum_positive (strip l)]) z.1
    rw [Int.ediv_eq_zero_of_lt h.1 h.2, zero_add] at z
    rw [strip_reading]
    exact add_nonneg (mul_nonneg (show (0:ℝ) ≤ low l by exact_mod_cast h.1) (hf 0)) (ih (strip l)
      (strip_bound l a) (by linarith [abs_nonneg (low l)]) z.2 _ (fun i => hf (i+1)))


end FormalResearch.Quantum.Renyi.Lower.Six
