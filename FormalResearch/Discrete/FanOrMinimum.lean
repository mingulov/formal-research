import FormalResearch.Discrete.FanStarExact

/-!
# A compact minimum with an attaining binary witness

Taking a one-variable minimum prices every finite target simultaneously.
At a minimizing q, a single binary OR instance needs exactly that price.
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


theorem orCost_cont (d : ℕ) (hp : 0 < P) (pl : P < 1) :
    ContinuousOn (orCost d P) (Set.Icc 0 1) := by
  have g : ContinuousOn (universalShare P) (Set.Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun z hz => (sub_pos.mpr ((mul_le_of_le_one_right hp.le hz.2).trans_lt pl)).ne')
  have y : ContinuousOn (fun q : ℝ => q^d) (Set.Icc 0 1) := continuousOn_id.pow d
  exact (g.div_const P).add (y.inf (((continuousOn_const.sub g).div_const P).mul y))

theorem exact_star (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    IsLeast (orCost d P '' Set.Icc 0 1) (inversePrice 1 d P) ∧
      AtDensity (biclique 1 d) P (priceAt 1 d P) := by
  obtain ⟨q,hq,g⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (orCost_cont d hp pl)
  have f := isMinOn_iff.mp g
  have b := test_star hd hp pl
  have n := (inverse_bounds le_rfl hd hp pl).1.trans_le (b.2 q hq)
  have t : StarBudget d P (orCost d P q) := by
    refine ⟨(f 0 ⟨le_rfl,zero_le_one⟩).trans ?_,f⟩
    simp [orCost,universalShare,zero_pow (by omega : d ≠ 0),div_self hp.ne']
  have a : AtDensity (biclique 1 d) P (orCost d P q)⁻¹ :=
    (star_budget_iff hd hp pl).mpr ⟨inv_pos.mpr n,by rwa [inv_inv]⟩
  have e : orCost d P q = inversePrice 1 d P := le_antisymm
    ((le_inv_comm₀ n (zero_lt_one.trans_le (generic_price le_rfl hd hp pl).1)).mpr
      (optimumAt_le a hp pl.le)) (b.2 q hq)
  refine ⟨⟨⟨q,hq,e⟩,?_⟩,(star_budget_iff hd hp pl).mpr
    ⟨zero_lt_one.trans_le (generic_price le_rfl hd hp pl).1,b⟩⟩
  rintro _ ⟨v,hv,rfl⟩
  exact b.2 _ hv

theorem star_or_cost (hd : 2 ≤ d) (hp : 0 < P)
    {α β : Law Bool} (a : α.p true = universalShare P q) (b : β.p true = P*q)
    (e : Paths.density (sides α β) binary = P)
    (h : Atomic (biclique 1 d) (sides α β) binary C) : 1 ≤ C * orCost d P q := by
  obtain ⟨U,J,r,u,j⟩ := biclique_spec le_rfl hd
  have v := or_covers (U:=U) (J:=J) (fun i hi => by rw [r.2.2,if_pos hi]) r.2.1 hp e h
  simp only [u,j,pow_one,a,b,mul_div_cancel_left₀ _ hp.ne'] at v
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,mul_left_comm,orCost]
  rw [mul_add,mul_div_cancel₀ _ hp.ne',min_def]
  split
  · exact v.1
  · rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact v.2

theorem star_or_attains (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    ∃ α β : Law Bool, Paths.density (sides α β) binary = P ∧
      ∀ C : ℝ, Atomic (biclique 1 d) (sides α β) binary C ↔ priceAt 1 d P ≤ C := by
  obtain ⟨⟨⟨q,hq,m⟩,_⟩,w⟩ := exact_star hd hp pl
  obtain ⟨an,al,k⟩ := share_spec hp pl hq.1 hq.2
  let α := coin (universalShare P q) an al
  let β := coin (P*q) (mul_nonneg hp.le hq.1) ((mul_le_of_le_one_right hp.le hq.2).trans pl.le)
  have e : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact k
  refine ⟨α,β,e,fun C => ⟨fun h => ?_,fun c => enlarge (w _ _ e) c⟩⟩
  have z := star_or_cost (q:=q) hd hp rfl rfl e h
  rw [m,inversePrice,← div_eq_mul_inv,one_le_div (zero_lt_one.trans_le
    (generic_price le_rfl hd hp pl).1)] at z
  exact z
end FormalResearch.Discrete.Paths.Fan
