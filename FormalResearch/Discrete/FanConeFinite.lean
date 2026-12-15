import FormalResearch.Discrete.FanConePeak

/-!
# Finite bounds for the whole degree cone

The same explicit one-hole relation always witnesses the lower
estimate even if a different relation realizes the maximum.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_finite (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (hk : d < k) :
    let n := (Fintype.card V:ℝ)
    max 1 (coneModel (n-1) d k) ≤ conePeak V d k ∧
      conePeak V d k ≤ 1 + coneModel (n-1) d k ∧
      conePeak V d k^k ≤ n^(k-d) := by
  intro n
  have g : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have a := cone_attained V hd hk
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨z,h,b⟩ := cone_witness v hd hk
  refine ⟨b.trans (a.2 h),?_⟩
  obtain ⟨R,D,K,e,u,r,p,l,t⟩ := a.1
  have w : 1 ≤ (1+(n-1))*surviving (uniformPair V) R (Paths.density (uniformPair V) R) := by
    rw [add_sub_cancel]
    exact width_count rfl
  have j := cone_upper (by omega : 0 < d) hk e u.le r p l rfl (sub_pos.mpr g) w
  rw [t,add_sub_cancel] at j
  exact j

theorem cone_probe (t : 0 < m) (hd : 0 < d) (hk : d < k) (p : 0 < a) :
    a^d * m^(k-d) ≤ ((1+a)*coneModel m d k)^k := by
  have v : 0 < k := by omega
  let z := (a/m)^(1/(k:ℝ))
  have y : 0 ≤ z := by unfold z; positivity
  have l : z^k = a/m := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
      Real.rpow_one]
  have e := cone_opt t hd hk y
  rw [l,mul_div_cancel₀ _ t.ne',mul_comm (coneModel _ _ _)] at e
  have u := pow_le_pow_left₀ (mul_nonneg t.le (pow_nonneg y _)) e k
  rw [mul_pow,← pow_mul,Nat.mul_comm d k,pow_mul,l,div_pow,
    show m^k = m^(k-d)*m^d by rw [← pow_add,Nat.sub_add_cancel hk.le]] at u
  refine le_trans ?_ u
  exact le_of_eq (by field_simp)

end FormalResearch.Discrete.Paths.Fan
