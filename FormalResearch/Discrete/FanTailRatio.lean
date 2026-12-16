import FormalResearch.Discrete.FanTailEnvelope

/-!
# Exponential indistinguishability for each fixed relation

With H the retained fraction, the price ratio for k against
d is H(d)/H(k). The decay is uniform in the second degree,
even when k is much larger.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



def starContrast (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (d k : ℕ) :=
  pointPrice (starCopies 1 k) p R / pointPrice (starCopies 1 d) p R

theorem contrast_retained (hd : 2 ≤ d) (hk : 2 ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    starContrast p R d k = starMass d p R / starMass k p R := by
  rw [starContrast,(single_price hd hp pl e).2.1,(single_price hk hp pl e).2.1,inv_div_inv]

theorem tail_charge (p₀ : 0 < P) (z : 0 ≤ q) (e : 1 ≤ C) (h : 0 ≤ L)
    (v : P ≤ C*a) (w : 1 ≤ (L+1)*a) (d : ℕ) :
    min P (a + (1-a)*q^d) ≤ min C (1+L*q^d) * min P a := by
  have b : 1 ≤ 1 + L*q^d := le_add_of_nonneg_right (by positivity)
  rcases le_total P a with t|t
  · rw [min_eq_left t]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left p₀.le (le_min e b))
  rw [min_eq_right t,min_mul_of_nonneg _ _ (nonneg_of_mul_nonneg_right (p₀.le.trans v) (zero_lt_one.trans_le e))]
  exact le_min ((min_le_left _ _).trans v) ((min_le_right _ _).trans (by
    linarith only [mul_le_mul_of_nonneg_right w (pow_nonneg z d)]))

theorem contrast_le (hd : 2 ≤ d) (hk : 2 ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (g : LowRatio p R P q)
    (z : 0 ≤ q) (c : 1 ≤ C) (h : 0 ≤ L)
    (v : P ≤ C*surviving p R P) (w : 1 ≤ (L+1)*surviving p R P) :
    starContrast p R d k ≤ min C (1+L*q^d) := by
  rw [contrast_retained hd hk hp pl e,div_le_iff₀ (single_price hk hp pl e).1]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm P]
  exact ((tail_envelope hd hp pl e g).2.trans (tail_charge hp z c h v w d)).trans
    (mul_le_mul_of_nonneg_left (tail_lower hk hp pl e)
      (le_min (zero_le_one.trans c) (by positivity)))

theorem fixed_relation_decay (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    ∃ L q : ℝ, 0 ≤ L ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ d k : ℕ, 2 ≤ d → 2 ≤ k → starContrast p R d k ≤ 1+L*q^d := by
  let f (i : V) := if rowMass p R i < P then rowMass p R i/P else 0
  obtain ⟨i,_,_,_⟩ := surviving_row e
  obtain ⟨j,_,z⟩ := exists_max_image univ f ⟨i,mem_univ _⟩
  have t : 0 ≤ f j ∧ f j < 1 := by
    unfold f
    split
    next n => exact ⟨div_nonneg (Law.mass_nonneg _ _) hp.le,(div_lt_one hp).mpr n⟩
    exact ⟨le_rfl,one_pos⟩
  have u : LowRatio p R P (f j) := by
    intro k s
    simpa only [f,if_pos s] using z k (mem_univ _)
  have a := surviving_pos e
  have y : 1 ≤ 1/surviving p R P := (one_le_div a).mpr (surviving_one _ _ _)
  refine ⟨1/surviving p R P-1,f j,sub_nonneg.mpr y,t.1,t.2,?_⟩
  intro d k hd hk
  exact (contrast_le hd hk hp pl e u t.1 y (sub_nonneg.mpr y)
    (by rw [div_mul_cancel₀ _ a.ne']; exact pl.le)
    (by rw [sub_add_cancel,div_mul_cancel₀ _ a.ne'])).trans (min_le_right _ _)
end FormalResearch.Discrete.Paths.Fan
