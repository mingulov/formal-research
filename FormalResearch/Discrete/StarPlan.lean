import FormalResearch.Discrete.StarScale

/-!
# Polynomial parameter choice

Keep the static color alphabet linear in the length. The repeated-ID
alphabet is only polynomial because the phase cap also covers collisions.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable {s : ℝ} {Q K L : ℕ}

def shades (r l : ℕ) := 2*r^3*l

theorem shades_bounds (hr : 3 ≤ r) (hl : 2 ≤ l) :
    2 ≤ shades r l ∧ r ≤ shades r l ∧ l ≤ shades r l ∧
    shades r l ≤ l^(2*r^3+1) := by
  have a : r ≤ r^3 := Nat.le_self_pow (by decide) _
  have b : 0 < 2*r^3 := by positivity
  have u : l ≤ 2*r^3*l := le_mul_of_one_le_left (Nat.zero_le _) b
  have v : 2*r^3 ≤ 2*r^3*l := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  unfold shades
  refine ⟨by omega,by omega,u,?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hl).le

theorem shades_margin (hr : 3 ≤ r) (hl : 2 ≤ l) :
    (1/2:ℝ) ≤ 1 - (r:ℝ)*r/shades r l ∧
      (1/2:ℝ) ≤ (1-(r:ℝ)*r/shades r l)^(r*l) := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have pl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have e : ((r*l:ℕ):ℝ)*((r:ℝ)*r/shades r l) = 1/2 := by
    unfold shades
    push_cast
    field_simp
  have v : (r:ℝ)*r/shades r l ≤ 1/2 := by
    have low : (1:ℝ) ≤ ((r*l:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r*l by nlinarith)
    exact (le_mul_of_one_le_left (by positivity) low).trans_eq e
  have h := one_add_mul_le_pow (a:=-((r:ℝ)*r/shades r l)) (by linarith) (r*l)
  rw [← sub_eq_add_neg] at h
  exact ⟨by linarith,by linarith⟩

theorem plan (r d : ℕ) (hr : 3 ≤ r) (hs : 0 ≤ s) (h : s < d*clockExcess) :
    ∃ B : ℕ, ∀ l : ℕ, 2 ≤ l →
      ∃ q I : ℕ, 0 < I ∧ shades r l * (I*9^q) ≤ l^B ∧
        (r:ℝ)*l*l*((9:ℝ)^(r-1))^q ≤ I*(clockFactor^d)^q ∧
        4*(shades r l:ℝ)^r*(2*(shades r l:ℝ))^s < speed d s ^ q := by
  have pos := clockFactor_pos
  obtain ⟨K,hK⟩ := exists_nat_gt ((9:ℝ)^(r-1)/clockFactor^d)
  have pk : 0 < K := by
    exact_mod_cast (show (0:ℝ) < K from lt_trans (by positivity) hK)
  have Kprice := (div_lt_iff₀ (by positivity)).mp hK
  obtain ⟨L,hL⟩ := copy_threshold r hs
  obtain ⟨A,hA⟩ := pow_unbounded_of_one_lt ((9:ℝ)*K) (speed_gt h)
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt (speed d s) (by norm_num : (1:ℝ) < 2)
  refine ⟨(2*r^3+1)*(4+(L+D)*A),?_⟩
  intro l hl
  obtain ⟨hQ,rQ,lQ,QL⟩ := shades_bounds hr hl
  obtain ⟨q,price,scale⟩ := covered hQ (speed_gt h) L A D hA.le hD.le
  refine ⟨q,r*l*l*K^q,by positivity,?_,?_,(hL _ hQ).trans_lt price⟩
  · rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left QL _)
    rw [pow_add]
    rw [mul_pow] at scale
    calc
      _ = (shades r l*(r*l*l))*(9^q*K^q) := by ring
      _ ≤ shades r l ^ 4 * shades r l ^ ((L+D)*A) := by
        apply Nat.mul_le_mul _ scale
        calc
          _ ≤ shades r l * (shades r l * shades r l * shades r l) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul rQ lQ) lQ)
          _ = _ := by ring
  push_cast
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) Kprice.le q)
    (show 0 ≤ (r:ℝ)*l*l by positivity)
  rw [mul_pow] at v
  linarith only [v]

end FormalResearch.Discrete.Tight.Star
