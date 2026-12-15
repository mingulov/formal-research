import FormalResearch.Discrete.FanShapePlan

/-!
# A common margin for every pin of an exclusive word

On the empty cylinder there is spare mass by the strict
later-only test. A nonempty cylinder matching the chosen word
uses at most half the low weight, independently of its length.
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


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


def twoCharge (d k : ℕ) (P q a b : ℝ) :=
  a*(1-(k:ℝ)/d*b) + P*q^(d-k)*b

theorem two_charge (hd : 2 ≤ d) (hk : k ≤ d) (hp : 0 < P) (g : Room d P q a)
    (bn : 0 ≤ b) (bl : b ≤ 1) :
    twoCharge d k P q a b ≤ P ∧
      (k = 0 ∨ b ≤ 1/2 → twoCharge d k P q a b + spare d P q a ≤ P) := by
  obtain ⟨n,l,_,_,_,j⟩ := g
  have t := mul_le_mul_of_nonneg_left (power_interpolate hd hk n.le l.le) hp.le
  have f : (k:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hk)
  have v : twoCharge d k P q a 1 ≤ P := by
    unfold twoCharge
    linarith only [t,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr j.le)]
  have t' : twoCharge d k P q a b ≤ (1-b)*a+b*P := by
    unfold twoCharge at *
    linarith only [mul_le_mul_of_nonneg_left v bn]
  have z : a ≤ P := (le_add_of_nonneg_right (mul_nonneg hp.le (pow_nonneg n.le _))).trans j.le
  refine ⟨t'.trans (by linarith only [mul_nonneg (sub_nonneg.mpr bl) (sub_nonneg.mpr z)]),?_⟩
  rintro (rfl|u)
  · unfold twoCharge
    rw [Nat.sub_zero,Nat.cast_zero,zero_div,zero_mul,sub_zero,mul_one]
    linarith only [show spare d P q a ≤ P-(a+P*q^d) from min_le_left _ _,
      mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg n.le d)) bl]
  · have s : spare d P q a ≤ (P-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [s,t',mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr z)]

def fixedLetter (v : V) : Law V where
  p i := if i = v then 1 else 0
  nn i := by split <;> simp
  total := by simp

theorem fixed_word_cost (hp : 0 < P) (pl : P < 1) (v : V)
    (S : Finset I) (x : I → V) :
    leafCost P (iid I (fixedLetter v)) S x ≤ 1 ∧
    (¬acceptsPin (fun i => i = v) S x → leafCost P (iid I (fixedLetter v)) S x = 0) := by
  refine ⟨(mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le pl.le)).trans
    (Law.mass_one _ _),?_⟩
  intro t
  unfold acceptsPin at t
  push Not at t
  obtain ⟨i,hi,z⟩ := t
  rw [leafCost,iid,onSet_prob,prod_eq_zero hi (show (fixedLetter v).p (x i) = 0
    from if_neg z),mul_zero]
end FormalResearch.Discrete.Paths.Fan
