import FormalResearch.Discrete.FanHighBatch

/-!
# Paying the low-row premium

The power as a function of the number of unpinned positions
lies below its chord. On an incompatible cylinder there is no
low-row charge, so only compatible rows need the redraw credit.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


theorem power_interpolate (hd : 2 ≤ d) (hk : k ≤ d) (qn : 0 ≤ q) (ql : q ≤ 1) :
    q^(d-k) ≤ q^d + (k:ℝ)/d * (1-q^d) := by
  have t := power_chord qn ql (d-k) k
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk] at t
  have dp : (0:ℝ) < d := by positivity
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ dp]
  linarith only [t]

theorem premium_chord (hd : 2 ≤ d) (hk : k ≤ d) (qn : 0 ≤ q) (ql : q ≤ 1)
    (yn : 0 ≤ y) (an : 0 ≤ a) (bn : 0 ≤ B)
    (e : y*(1-q^d) ≤ a*(B+z)) :
    y*q^(d-k) ≤ y*q^d + a*B + a*((k:ℝ)/d)*z := by
  have dp : (0:ℝ) < d := by positivity
  have f : (k:ℝ)/d ≤ 1 := (div_le_one dp).mpr (Nat.cast_le.mpr hk)
  have g : (0:ℝ) ≤ k/(d:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (power_interpolate hd hk qn ql) yn,
    mul_le_mul_of_nonneg_left e g,mul_le_of_le_one_left (mul_nonneg an bn) f]

theorem low_discount (hd : 2 ≤ d) (hk : S.card ≤ d) (hp : 0 < P)
    (bl : β.mass F < P) (an : 0 ≤ a) (yn : 0 ≤ y) (bn : 0 ≤ B)
    (e : y*(1-(β.mass F/P)^d) ≤ a*(B+z)) (x : I → V) :
    let q := β.mass F/P
    let l := y*q^d
    let u := iid I (restrictLaw β F)
    (0 < l → GoodRow (univ : Finset I) F u) ∧
    l*leafCost P u S x ≤ y*leafPrior β S x ∧
    l*leafCost P u S x ≤ (l + a*B + a * (if acceptsPin F S x then 1 else 0) *
      ((S.card:ℝ)/d)*z) * leafPrior β S x := by
  intro q l u
  have qn := div_nonneg (Law.mass_nonneg β F) hp.le
  have ql := (div_le_one hp).mpr bl.le
  have n : 0 ≤ l := mul_nonneg yn (pow_nonneg qn _)
  have pn := leaf_nonneg β S x
  have ap : 0 ≤ a*B := mul_nonneg an bn
  have good : 0 < l → GoodRow (univ : Finset I) F u := by
    intro g
    have bp : 0 < β.mass F := (Law.mass_nonneg β F).lt_of_ne (by
      intro f; simp [l,q,← f,zero_pow (by omega : d ≠ 0)] at g)
    exact (direct_row bp le_rfl _).1
  refine ⟨good,?_⟩
  have v : l*leafCost P u S x ≤ y*q^(d-S.card)*leafPrior β S x := by
    rcases (Law.mass_nonneg β F).eq_or_lt with f|bp
    · have h : l = 0 := by simp [l,q,← f,zero_pow (by omega : d ≠ 0)]
      rw [h,zero_mul]
      exact mul_nonneg (mul_nonneg yn (pow_nonneg qn _)) pn
    unfold l
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (low_charge hp bp hk x) yn
  refine ⟨v.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right yn (pow_le_one₀ qn ql)) pn),?_⟩
  split
  next =>
    rw [mul_one]
    exact v.trans (mul_le_mul_of_nonneg_right (premium_chord hd hk qn ql yn an bn e) pn)
  next bad =>
    rw [mul_zero,zero_mul,zero_mul,add_zero]
    suffices l * leafCost P u S x = 0 by rw [this]; exact mul_nonneg (add_nonneg n ap) pn
    rcases (Law.mass_nonneg β F).eq_or_lt with f|bp
    · simp [l,q,← f,zero_pow (by omega : d ≠ 0)]
    · have t : u.mass (onSet S x) = 0 := by
        by_contra z
        exact bad (low_matched bp x z)
      rw [leafCost,t,mul_zero,mul_zero]
end FormalResearch.Discrete.Paths.Fan
