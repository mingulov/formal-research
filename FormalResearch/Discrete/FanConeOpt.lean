import FormalResearch.Discrete.FanConeTransfer

/-!
# The one-dimensional dilation objective

For an allowed ratio k/d the unconstrained maximum has a simple
power formula. It is an upper certificate even when the contact
point is above one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

def coneArg (m : ℝ) (d k : ℕ) := ((d:ℝ)/((k-d:ℕ)*m))^(1/(k:ℝ))

def coneModel (m : ℝ) (d k : ℕ) :=
  let u := coneArg m d k
  m*u^d / (1+m*u^k)

theorem cone_contact (t : 0 < m) (hd : 0 < d) (hk : d < k) :
    0 < coneArg m d k ∧ ((k-d:ℕ):ℝ)*m*coneArg m d k^k = d := by
  have f : (0:ℝ) < (k-d:ℕ) := by exact_mod_cast (show 0 < k-d by omega)
  have g : 0 < k := by omega
  unfold coneArg
  refine ⟨by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_one,mul_div_cancel₀ _ (by positivity : ((k-d:ℕ):ℝ)*m ≠ 0)]

theorem cone_pos (t : 0 < m) (hd : 0 < d) (hk : d < k) : 0 < coneModel m d k := by
  have n := (cone_contact t hd hk).1
  unfold coneModel
  positivity

theorem cone_opt (t : 0 < m) (hd : 0 < d) (hk : d < k) (p : 0 ≤ q) :
    m*q^d ≤ coneModel m d k * (1+m*q^k) := by
  let u := coneArg m d k
  obtain ⟨y,r⟩ := cone_contact t hd hk
  have a : 0 < u := y
  have g := wide_amgm hd (by omega : 0 < k-d) a.le p
  rw [Nat.add_sub_cancel' hk.le] at g
  have v := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ m*u^d)
  have f : u^k = u^d*u^(k-d) := by rw [← pow_add,Nat.add_sub_cancel' hk.le]
  have z : ((k-d:ℕ):ℝ)*m*u^k = d := r
  change _ ≤ m*u^d/(1+m*u^k)*(1+m*q^k)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  have w := congrArg (fun c : ℝ => c*(u^d-q^d)) z
  rw [f] at v w ⊢
  linarith only [v,w]

theorem cone_compare (t : 0 < m) (hd : 0 < d) (hk : d < k)
    (rate : d*K ≤ k*D) (n : 0 ≤ q) (l : q ≤ 1) :
    m*q^D ≤ coneModel m d k * (1+m*q^K) := by
  obtain ⟨v,p,_,e⟩ := wide_choose (pow_nonneg n D) (pow_le_one₀ n l) zero_lt_one hd
  rw [one_mul] at e
  have g : v^k ≤ q^K := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg p k) (pow_nonneg n K) hd.ne').mp
    rw [← pow_mul,Nat.mul_comm k d,pow_mul,← e,← pow_mul,← pow_mul,Nat.mul_comm D k,Nat.mul_comm K d]
    exact pow_le_pow_of_le_one n l rate
  rw [e]
  exact (cone_opt t hd hk p).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left g t.le) _) (cone_pos t hd hk).le)

end FormalResearch.Discrete.Paths.Fan
