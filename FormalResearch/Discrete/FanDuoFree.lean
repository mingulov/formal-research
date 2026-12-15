import FormalResearch.Discrete.FanDuoExact

/-!
# The smaller sharp loss if the starting price is one

Putting the unit requirement on the old star changes the
optimization from a ratio of two sums to a difference of powers.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

def freeArg (d k : ℕ) := exp (log ((d:ℝ)/k)/(k-d:ℕ))

def freeRetention (d k : ℕ) := 1 - freeArg d k ^ d + freeArg d k ^ k

theorem free_arg (hd : 2 ≤ d) (hk : d < k) :
    0 < freeArg d k ∧ freeArg d k < 1 ∧ k*freeArg d k ^ (k-d) = (d:ℝ) := by
  have n : 0 < k := by omega
  have l : (0:ℝ) < (k-d:ℕ) := by exact_mod_cast (show 0 < k-d by omega)
  have f : 0 < (d:ℝ)/k := by positivity
  have g : (d:ℝ)/k < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk)
  refine ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (log_neg f g) l),?_⟩
  rw [freeArg,← exp_nat_mul,mul_div_cancel₀ _ l.ne',exp_log f,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]

theorem free_retained (hd : 2 ≤ d) (hk : d < k) :
    0 < freeRetention d k ∧ freeRetention d k < 1 := by
  obtain ⟨x,l,_⟩ := free_arg hd hk
  unfold freeRetention
  exact ⟨add_pos (sub_pos.mpr (pow_lt_one₀ x.le l (by omega))) (pow_pos x _),
    by linarith only [duo_powers hk x l]⟩

theorem duo_difference (hd : 2 ≤ d) (hk : d < k) (v : 0 ≤ q) :
    q^d - q^k ≤ 1 - freeRetention d k := by
  let u := freeArg d k
  obtain ⟨p,_,s⟩ := free_arg hd hk
  have r := wide_amgm (show 0 < d by omega) (show 0 < k-d by omega) p.le v
  have g : k*u^k = d*u^d := by
    conv_lhs => rw [← Nat.sub_add_cancel hk.le,pow_add]
    rw [Nat.sub_add_cancel hk.le,← mul_assoc,show (k:ℝ)*u^(k-d) = d from s]
  rw [Nat.add_sub_cancel' hk.le,Nat.cast_sub hk.le,show (d:ℝ)+(k-d:ℝ) = k by ring,s] at r
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  unfold freeRetention
  unfold u at g
  linarith only [r,g]

theorem duo_free_bound (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2)
    (w : Atomic (starCopies 1 d) p R 1) :
    freeRetention d k ≤ starMass k p R := by
  obtain ⟨i,g⟩ := duo_row e t
  have f : 1 ≤ starMass d p R := inverse_feasible zero_lt_one (by rwa [inv_one])
  have l := duo_difference hd hk (wide_nonneg p R hp i)
  have r := duo_drop hd hk hp pl e g
  dsimp only at r
  linarith only [f,l,r]

end FormalResearch.Discrete.Paths.Fan
