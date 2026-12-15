import FormalResearch.Discrete.FanConeProfile

/-!
# A common table for all bounded multipliers

Choose one missing cell in each row but one. Here they are all
in the same column. Neither the prior nor the relation depends
on the degree pair or on the desired approximation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_atoms (h : 2 ≤ n) (hd : 0 < d) (hk : d < k)
    (hD : 2 ≤ D) (hK : D ≤ K) (rate : d*K ≤ k*D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : ∀ i, 0 < (p 1).p i → 1 ≤ n*(p 1).p i) :
    starContrast p R D K ≤ 1 + coneModel (n-1) d k ∧
      starContrast p R D K^k ≤ n^(k-d) := by
  obtain ⟨i,u,_,g⟩ := surviving_row e
  have v := (t i u).trans (mul_le_mul_of_nonneg_left g (by linarith))
  have w : 1 ≤ (1+(n-1))*surviving p R P := by rwa [add_sub_cancel]
  have z := cone_upper hd hk hD hK rate hp pl e (by linarith : 0 < n-1) w
  rwa [add_sub_cancel] at z

theorem cone_universal_table (g : 1 < y) :
    ∃ N : ℝ, ∀ {U : Type} [Fintype U] [Nontrivial U] (v : U), N ≤ (Fintype.card U:ℝ) →
      ∀ {d k : ℕ}, 2 ≤ d → d < k →
      ∃ D K : ℕ, 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧
        ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P : ℝ},
        0 < P → P < 1 → Paths.density p R = P → 1 ≤ Fintype.card U * surviving p R P →
        ∀ {s t : ℕ}, 2 ≤ s → s ≤ t → d*t ≤ k*s →
        starContrast p R s t ≤ y*starContrast (uniformPair U) (oneHole v) D K := by
  obtain ⟨N,j⟩ := eventually_atTop.mp (cone_bound g)
  refine ⟨N+1,?_⟩
  intro U _ _ v n d k hd hk
  obtain ⟨D,K,h,u,f,a⟩ := cone_hole v hd hk
  refine ⟨D,K,h,u,f,?_⟩
  intro V _ p R P hp pl e w s t hs ht r
  have l : 1 ≤ (1+((Fintype.card U:ℝ)-1))*surviving p R P := by rwa [add_sub_cancel]
  exact (j _ (le_sub_iff_add_le.mpr n) (by omega) hk hs ht r hp pl e l).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans a) (zero_lt_one.trans g).le)

theorem cone_double (t : 0 < m) : coneModel m 2 4 = √m/2 := by
  have z := cone_pos t (show 0 < 2 by decide) (show 2 < 4 by decide)
  have f := cone_power t (show 0 < 2 by decide) (show 2 < 4 by decide)
  apply (pow_left_inj₀ z.le (by positivity) (show 4 ≠ 0 by decide)).mp
  norm_num at f
  rw [div_pow,show (√m)^4 = m^2 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt t.le]]
  linarith only [f]

theorem cone_doubling (V : Type) [Fintype V] [Nontrivial V] :
    let n := (Fintype.card V:ℝ)
    IsGreatest (coneResponses V 2 4) (conePeak V 2 4) ∧
      max 1 (√(n-1)/2) ≤ conePeak V 2 4 ∧ conePeak V 2 4 ≤ 1+√(n-1)/2 := by
  intro n
  have h : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have e := cone_finite V (by decide : 2 ≤ 2) (by decide : 2 < 4)
  dsimp only at e
  have u := cone_double (sub_pos.mpr h)
  unfold n at u
  rw [u] at e
  exact ⟨cone_attained V (by decide) (by decide),e.1,e.2.1⟩

end FormalResearch.Discrete.Paths.Fan
