import FormalResearch.Discrete.FanSliceGain

/-!
# Uniform witnesses in every large alphabet

Choose the column count by rounding, then use one step at the
first possible degree. No divisibility conditions are imposed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}

theorem slice_feasible (V : Type) [Fintype V] [Nontrivial V] {s : ℕ}
    (u : 0 < s) (l : s+2 ≤ Fintype.card V) (hk : d < k) (z : sliceGrid d k e) (h : 2 ≤ e) :
    let n := (Fintype.card V:ℝ)
    sliceValue n s e / sliceValue n s (e+1) ∈ coneResponses V d k := by
  intro n
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have a : s ≤ (univ.erase v).card := by rw [card_erase_of_mem (mem_univ v),card_univ]; omega
  obtain ⟨S,b,t⟩ := exists_subset_card_eq a
  have o : v ∉ S := fun w => notMem_erase v _ (b w)
  obtain ⟨f,j⟩ := slice_table v S o (by omega) (by omega)
  rw [t] at f j
  have g : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  obtain ⟨p,r,_⟩ := slice_params g (by exact_mod_cast u : 0 < (s:ℝ)) (by unfold n; exact_mod_cast l)
  refine ⟨sliceTable v S,e,e+1,h,Nat.lt_succ_self e,slice_next hk z,
    p.trans_eq f.symm,f.trans_lt r,?_⟩
  rw [contrast_retained h (by omega) p r f,j e h,j _ (by omega)]

theorem slice_test_limit {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    {D K E : ℕ → ℕ} (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i ∧ sliceGrid (D i) (K i) (E i) ∧ 2 ≤ E i)
    (u : Tendsto (fun i => (E i:ℝ)/((Fintype.card (V i):ℝ)^2 * log (Fintype.card (V i))))
      atTop (𝓝 x)) (p : 0 < x) (r : x < b) (w : b < 1) (h : y < 1/b) :
    ∀ᶠ i in atTop, y < (Fintype.card (V i):ℝ)^2 * (conePeak (V i) (D i) (K i) - 1) := by
  let N i := (Fintype.card (V i):ℝ)
  let B (i : ℕ) := ⌊b*N i⌋₊
  have z := p.trans r
  have g := slice_gain_limit l p r (slice_floor_scale l z) u
  have a := (tendsto_const_nhds (x:=b)).add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop l)
  rw [add_zero] at a
  filter_upwards [t,(tendsto_order.mp g).1 _ h, a.eventually_lt_const w,
    (l.const_mul_atTop z).eventually_ge_atTop 1] with i v j q c
  have n : 0 < N i := by unfold N; positivity
  have f : B i+2 ≤ Fintype.card (V i) := by
    have e : b*N i+2 < N i := by
      have d := (mul_lt_mul_of_pos_right q n)
      rw [add_mul,div_mul_cancel₀ _ n.ne',one_mul] at d
      exact d
    have o : (B i:ℝ)+2 ≤ N i := (add_le_add_left (Nat.floor_le (mul_nonneg z.le n.le)) 2).trans e.le
    unfold N at o
    exact_mod_cast o
  have m := slice_feasible (V i) (Nat.floor_pos.mpr c) f v.2.1 v.2.2.1 v.2.2.2
  exact j.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub ((cone_attained (V i) v.1 v.2.1).2 m) le_rfl) (sq_nonneg _))

end FormalResearch.Discrete.Paths.Fan
