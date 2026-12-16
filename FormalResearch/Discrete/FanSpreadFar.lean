import FormalResearch.Discrete.FanSpreadBelow

/-!
# A power bound for producing a large shared neighborhood on the high side
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

theorem spread_quadratic (hp : 0 < P) (pl : P ≤ 1) (ha : 2 ≤ a) :
    ((a:ℝ)*(1-P))^2*P^a ≤ 9 := by
  let m := a/2
  have n := sub_nonneg.mpr pl
  have t := overlap_decay n (by linarith only [hp]) m
  rw [sub_sub_cancel] at t
  have j : (a:ℝ) ≤ 3*m := by
    exact_mod_cast (show a ≤ 3*m by unfold m; omega)
  have g : (a:ℝ)*(1-P)*P^m ≤ 3 := by
    linarith only [t,mul_le_mul_of_nonneg_right j (mul_nonneg n (pow_nonneg hp.le m)),
      pow_nonneg hp.le m]
  have w := pow_le_pow_of_le_one hp.le pl (by unfold m; omega : m*2 ≤ a)
  rw [pow_mul] at w
  refine le_trans (mul_le_mul_of_nonneg_left w (sq_nonneg _)) ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) g 2).trans (by norm_num)

theorem spread_far (hp : 0 < P) (pl : P ≤ 1) (ha : 2 ≤ a) (h : 1/2 ≤ P)
    (m : 1 ≤ M) (l : 162*(M:ℝ) ≤ a*(1-P)) :
    (1+8*a*(1-P))*M*P^a ≤ P := by
  let L := (a:ℝ)*(1-P)
  have n : 1 ≤ L := by
    unfold L
    linarith only [l,show (1:ℝ) ≤ M by exact_mod_cast m]
  have k : 18*((1+8*L)*M) ≤ L^2 := by
    change 162*(M:ℝ) ≤ L at l
    linarith only [mul_le_mul_of_nonneg_right n (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_right l (zero_le_one.trans n)]
  have u := mul_le_mul_of_nonneg_right k (pow_nonneg hp.le a)
  unfold L at u
  linarith only [u,spread_quadratic hp pl ha,h]

def spreadReserve (M : ℕ) := (M:ℝ)*(1+162*M)

theorem spread_reserve (m : 1 ≤ M) : 1 ≤ spreadReserve M :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast m)
    (le_add_of_nonneg_right (by positivity))

def spreadTarget (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (M a : ℕ) (P : ℝ) :=
  ∃ X Y : V → Prop, P-spreadReserve M/a ≤ (p 1).mass X ∧ P^a ≤ (p 0).mass Y ∧
    ∀ s t, X s → Y t → R (sides s t)

theorem spread_target_far (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ M) (ha : 2 ≤ a) (h : 1/2 ≤ P)
    (m : 1 ≤ M) (l : 162*(M:ℝ) ≤ a*(1-P)) :
    spreadTarget p R M a P := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  obtain ⟨v,_,s,_,_,_,z⟩ := spread_hub hp e size (by omega : 1 ≤ a)
  have y := spread_far hp pl ha h m l
  have n : 0 < (1+8*a*(1-P))*M := by have := sub_nonneg.mpr pl; positivity
  have u := le_of_mul_le_mul_left (y.trans z) n
  refine ⟨fun s => R (sides s v),fun t => t=v,?_,by rw [Law.mass_single]; exact u,
    fun _ _ g h => h.symm ▸ g⟩
  exact le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (spread_reserve m) (Nat.cast_nonneg _)) _) s

end FormalResearch.Discrete.Paths.Fan
