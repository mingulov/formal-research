import FormalResearch.Discrete.FanConeOpt

/-!
# Two simultaneous bounds for a dilation cone

The power bound is sharp near the diagonal, while the optimized
tangent loses less than one unit when the amplification is large.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_contact_mul (t : 0 < m) (hd : 0 < d) (hk : d < k) :
    (k:ℝ)*coneModel m d k = (k-d:ℕ)*m*coneArg m d k^d := by
  obtain ⟨n,h⟩ := cone_contact t hd hk
  have v : ((k-d:ℕ):ℝ)*(1+m*coneArg m d k^k) = k := by
    rw [mul_add,mul_one,← mul_assoc,h,Nat.cast_sub hk.le]
    ring
  unfold coneModel
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  linarith only [congrArg (fun z : ℝ => z*m*coneArg m d k^d) v]

theorem cone_power (t : 0 < m) (hd : 0 < d) (hk : d < k) :
    (k:ℝ)^k * coneModel m d k^k = (d:ℝ)^d * ((k-d:ℕ)*m)^(k-d) := by
  rw [← mul_pow,cone_contact_mul t hd hk,mul_pow,← pow_mul,Nat.mul_comm d k,pow_mul]
  have h := (cone_contact t hd hk).2
  rw [show (((k-d:ℕ):ℝ)*m)^k = (((k-d:ℕ):ℝ)*m)^d * (((k-d:ℕ):ℝ)*m)^(k-d) by
    rw [← pow_add,Nat.add_sub_cancel' hk.le],mul_right_comm,← mul_pow,h]

theorem cone_power_transfer (b : 0 ≤ x) (t : 0 < m) (_hd : 0 < d) (_hk : d < k)
    (hD : 0 < D) (hK : D ≤ K) (rate : d*K ≤ k*D) (g : x^K ≤ (1+m)^(K-D)) :
    x^k ≤ (1+m)^(k-d) := by
  have u : (K-D)*k ≤ (k-d)*K := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm K k,Nat.mul_comm D k]
    exact Nat.sub_le_sub_left rate _
  apply (pow_le_pow_iff_left₀ (pow_nonneg b _) (by positivity) (show K ≠ 0 by omega)).mp
  rw [← pow_mul,Nat.mul_comm k K,pow_mul,← pow_mul (1+m)]
  refine (pow_le_pow_left₀ (pow_nonneg b _) g k).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) u

theorem cone_upper (hd : 0 < d) (hk : d < k) (hD : 2 ≤ D) (hK : D ≤ K)
    (rate : d*K ≤ k*D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : 0 < m) (w : 1 ≤ (1+m)*surviving p R P) :
    starContrast p R D K ≤ 1+coneModel m d k ∧
      starContrast p R D K^k ≤ (1+m)^(k-d) := by
  refine ⟨cone_transfer hD hK hp pl e t (cone_pos t hd hk).le w
    (fun _ n l => cone_compare t hd hk rate n l),?_⟩
  have z := (jump_bound hD hK hp pl e).1
  apply cone_power_transfer (zero_le_one.trans z) t hd hk (by omega : 0 < D) hK rate
  have a := (single_price (hD.trans hK) hp pl e).1
  have b := base_retained (hD.trans hK) hp pl e
  rcases le_or_gt P (surviving p R P) with u|u
  · rw [baseShare,min_eq_left ((one_le_div hp).mpr u)] at b
    have g : starContrast p R D K ≤ 1 := by
      rw [contrast_retained hD (hD.trans hK) hp pl e,div_le_one a]
      exact (star_copy_value hD hp pl e).2.1.trans b
    rw [le_antisymm g z,one_pow]
    exact one_le_pow₀ (by linarith)
  rw [baseShare,min_eq_right ((div_le_one hp).mpr u.le)] at b
  refine (jump_ratio hD hK hp pl e).trans (pow_le_pow_left₀
    (div_nonneg (zero_le_one.trans (count_ge_one p hp pl.le)) a.le) ?_ _)
  rw [div_le_iff₀ a]
  refine (tag_count_cap p P).trans ((min_le_right _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+m))
  rw [← one_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right w hp.le

end FormalResearch.Discrete.Paths.Fan
