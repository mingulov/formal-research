import FormalResearch.Discrete.FanWideStrict

/-!
# The single low row on two letters

The mass that can disappear is now bounded by a difference of
unweighted powers. The same row ratio controls the later price
through the rejection-weighted lower bound.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

theorem duo_row (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    ∃ i : V, ∀ v, v ≠ i → P ≤ rowMass p R v := by
  have g : (wideLow p R P).card ≤ 1 := by
    have a : (Fintype.card V:ℝ) ≤ 1+1 := by norm_num; exact_mod_cast t
    exact_mod_cast wide_size e a
  rcases (wideLow p R P).eq_empty_or_nonempty with l|l
  · obtain ⟨i,_⟩ := surviving_row e
    refine ⟨i,fun v _ => le_of_not_gt (fun b => ?_)⟩
    have q : v ∈ wideLow p R P := mem_filter.mpr ⟨mem_univ _,b⟩
    rw [l] at q
    exact (notMem_empty _ q)
  obtain ⟨i,m⟩ := l
  exact ⟨i,fun v a => le_of_not_gt fun b => a
    (card_le_one_iff.mp g (mem_filter.mpr ⟨mem_univ _,b⟩) m)⟩

theorem duo_drop (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) {i : V} (t : ∀ v, v ≠ i → P ≤ rowMass p R v) :
    let q := tagRatio p R P i
    starMass d p R - starMass k p R ≤ q^d - q^k := by
  intro q
  let J := children (starCopies 1 k) (.inl 0)
  have r := Fan.one_copy (show 0 < k by omega)
  have c : J.card = d+(k-d) := by rw [copies_active]; omega
  obtain ⟨x,W,ν,s,a⟩ := flow_many r c hd hp pl e
  have f : W ≤ starMass k p R :=
    inverse_feasible a.pos ⟨ν,a.valid,by rw [e]; exact a.pay⟩
  have g : ∑ v, x v * tagRatio p R P v ^ (k-d) = W := by
    simp only [← a.tracked,← mul_sum,center_prob_eq,Law.total,mul_one]
  refine (sub_le_sub_left f _).trans ?_
  rw [← s.full,← g,← sum_sub_distrib,sum_eq_single i]
  · have z := wide_nonneg p R hp i
    have l : q ≤ 1 := min_le_left _ _
    have w := mul_le_mul_of_nonneg_right (s.row i)
      (sub_nonneg.mpr (pow_le_one₀ (n:=k-d) z l))
    rw [mul_sub,mul_one,mul_sub,mul_one,← pow_add,Nat.add_sub_cancel' hk.le] at w
    exact w
  · intro j _ n
    rw [tagRatio,min_eq_left ((one_le_div hp).mpr (t _ n)),one_pow,mul_one,sub_self]
  simp

theorem duo_floor (hk : 2 ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) {i : V} (t : ∀ v, v ≠ i → P ≤ rowMass p R v) :
    orValue k P (tagRatio p R P i) ≤ starMass k p R := by
  have g := star_rejected (Fan.one_copy (by omega : 0 < k))
    (by rw [copies_active]; exact hk) hp pl e
  rw [copies_active] at g
  refine le_trans ?_ (inverse_feasible (floor_pos hp pl e k) g)
  rw [floor_rejected pl e]
  conv_lhs => rw [← (rejected pl e).av_const (orValue _ _ _)]
  apply Law.av_le
  intro v
  by_cases a : v = i
  · subst v; exact le_rfl
  change _ ≤ orValue k P (min 1 (rowMass p R v/P))
  rw [min_eq_left ((one_le_div hp).mpr (t v a)),orValue_end _ hp pl]
  exact orValue_le _ _ _

end FormalResearch.Discrete.Paths.Fan
