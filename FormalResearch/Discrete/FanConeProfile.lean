import FormalResearch.Discrete.FanConeSplit

/-!
# The complete bounded-multiplier profile

The loss is relative and uniform in the degree budget, with no
condition on how fast either endpoint moves.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_uniform (g : 1 < y) :
    ∀ᶠ m : ℝ in atTop, ∀ {d k : ℕ}, 0 < d → d < k → ∀ {x : ℝ}, 0 ≤ x →
      x^k ≤ (1+m)^(k-d) → x ≤ 1+coneModel m d k → x ≤ y*coneModel m d k := by
  let z := √y
  have t : 0 < y := zero_lt_one.trans g
  have e : z*z = y := Real.mul_self_sqrt t.le
  have f : 1 < z := by
    have a : 0 ≤ z := Real.sqrt_nonneg _
    by_contra! h
    linarith only [e,g,mul_le_of_le_one_left a h,h]
  let a := max 1 (1/(z-1))
  have p : 1 ≤ a := le_max_left _ _
  have j := zero_lt_one.trans_le p
  have c : 1+1/a ≤ z := by
    have l : 1 ≤ a*(z-1) := (div_le_iff₀ (sub_pos.mpr f)).mp (le_max_right _ _)
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ j,mul_comm]
    exact l
  obtain ⟨r,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt f).eventually
    (eventually_ge_atTop (2*a))).exists
  filter_upwards [eventually_ge_atTop ((2*a)^r),eventually_ge_atTop (1:ℝ)] with m b l
  intro d k hd hk x v w s
  refine (cone_split l hd hk p f.le h b v w s).trans ?_
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left c
    (zero_lt_one.trans f).le).trans_eq e) (cone_pos (zero_lt_one.trans_le l) hd hk).le

theorem cone_bound (g : 1 < y) :
    ∀ᶠ m : ℝ in atTop, ∀ {d k D K : ℕ}, 0 < d → d < k → 2 ≤ D → D ≤ K → d*K ≤ k*D →
      ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P : ℝ},
      0 < P → P < 1 → Paths.density p R = P → 1 ≤ (1+m)*surviving p R P →
      starContrast p R D K ≤ y*coneModel m d k := by
  filter_upwards [cone_uniform g,eventually_gt_atTop (0:ℝ)] with m u t
  intro d k D K hd hk hD hK r V _ p R P hp pl e w
  have b := cone_upper hd hk hD hK r hp pl e t w
  exact u hd hk (zero_le_one.trans (jump_bound hD hK hp pl e).1) b.2 b.1

theorem cone_profile (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    {D K : ℕ → ℕ} (a : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (b : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i) :
    Tendsto (fun i => conePeak (V i) (D i) (K i) /
      coneModel (Fintype.card (V i)-1) (D i) (K i)) atTop (𝓝 1) := by
  have z (i : ℕ) : 0 < (Fintype.card (V i):ℝ)-1 := sub_pos.mpr
    (by exact_mod_cast (Fintype.one_lt_card (α:=V i)))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y l
    filter_upwards [b] with i t
    have p := cone_pos (z i) (show 0 < D i by omega) t.2
    exact l.trans_le ((one_le_div p).mpr
      ((le_max_right _ _).trans (cone_finite (V i) t.1 t.2).1))
  intro y l
  obtain ⟨x,g,h⟩ := exists_between l
  obtain ⟨N,j⟩ := eventually_atTop.mp (cone_uniform g)
  filter_upwards [b,a.eventually (eventually_ge_atTop (N+1))] with i t o
  have p := cone_pos (z i) (show 0 < D i by omega) t.2
  obtain ⟨r,u,v⟩ := cone_finite (V i) t.1 t.2
  refine ((div_le_iff₀ p).mpr (j _ (le_sub_iff_add_le.mpr o) (by omega) t.2
    (zero_le_one.trans ((le_max_left _ _).trans r)) ?_ u)).trans_lt h
  rwa [add_sub_cancel]

end FormalResearch.Discrete.Paths.Fan
