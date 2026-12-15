import FormalResearch.Discrete.FanWideMoment

/-!
# A scalar reduction for all pairs of degrees

At most m=n−1 low rows contribute, and the same effective ratio
can be used in a d-star upper bound and a k-star lower bound.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {x : V → ℝ} {m q : ℝ} {h : ℕ}

theorem wide_size (e : Paths.density p R = P) (b : (Fintype.card V:ℝ) ≤ m+1) :
    ((wideLow p R P).card:ℝ) ≤ m := by
  obtain ⟨i,_,g,_⟩ := surviving_row e
  have t : wideLow p R P ⊆ univ.erase i := by
    intro v hv
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (not_lt.mpr g) (mem_filter.mp hv).2
  have r := card_le_card t
  rw [card_erase_of_mem (mem_univ _),card_univ] at r
  have a : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have j : ((wideLow p R P).card:ℝ)+1 ≤ Fintype.card V := by
    exact_mod_cast (show (wideLow p R P).card+1 ≤ Fintype.card V by omega)
  linarith

theorem wide_low_bill (s : WideStart p R P d x) :
    starMass d p R ≤ surviving p R P/P + ∑ v ∈ wideLow p R P, x v := by
  rw [← s.full,surviving,highMass,wideLow,sum_filter,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [highWeight]
  rcases le_or_gt P (rowMass p R i) with b|b
  · rw [if_pos b,if_neg (not_lt.mpr b),add_zero]
    exact s.prior _
  rw [if_neg (not_le.mpr b),if_pos b,zero_div,zero_add]

theorem wide_choose (z : 0 ≤ a) (l : a ≤ m) (t : 0 < m) (hd : 0 < d) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a = m*q^d := by
  have v := div_nonneg z t.le
  refine ⟨(a/m)^(1/(d:ℝ)),Real.rpow_nonneg v _,
    Real.rpow_le_one v ((div_le_one t).mpr l) (by positivity),?_⟩
  rw [← Real.rpow_mul_natCast v,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
    Real.rpow_one,mul_div_cancel₀ _ t.ne']

theorem wide_reduce (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (b : (Fintype.card V:ℝ) ≤ m+1) (t : 1 ≤ m) :
    let A := baseShare p R P
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ m*q^d ≤ 1 ∧
      starMass d p R ≤ A + m*q^d ∧ A+(1-A)*(m*q^k) ≤ starMass k p R := by
  intro A
  have z := (star_copy_value hd hp pl e).2.1
  have y := base_retained (hd.trans hk.le) hp pl e
  rcases le_or_gt P (surviving p R P) with f|f
  · have g : A = 1 := min_eq_left ((one_le_div hp).mpr f)
    refine ⟨0,le_rfl,zero_le_one,?_⟩
    simpa [g,zero_pow (by omega : d ≠ 0)] using And.intro z (g.symm.trans_le y)
  let J := children (starCopies 1 k) (.inl 0)
  have r := Fan.one_copy (show 0 < k by omega)
  have c : J.card = d+(k-d) := by rw [copies_active]; omega
  obtain ⟨x,W,ν,s,a⟩ := flow_many r c hd hp pl e
  let L := ∑ v ∈ wideLow p R P, x v
  have l : L ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => s.nn i)).trans (s.full.trans_le z)
  obtain ⟨q,n,u,w⟩ := wide_choose (sum_nonneg (fun i _ => s.nn i))
    (l.trans t) (zero_lt_one.trans_le t) (show 0 < d by omega)
  refine ⟨q,n,u,w.symm.trans_le l,?_,?_⟩
  · have v : A = surviving p R P/P := min_eq_right ((div_le_one hp).mpr f.le)
    rw [v,← w]
    exact wide_low_bill s
  have g := wide_moment (show 0 < d by omega) (show 0 < k-d by omega) n
    (wide_nonneg p R hp) s.nn s.row (wide_size e b) w
  rw [Nat.add_sub_cancel' hk.le] at g
  exact (add_le_add_right (mul_le_mul_of_nonneg_left g
    (sub_nonneg.mpr (base_bounds hp e).2)) A).trans (flow_refill r hp pl e a f)

end FormalResearch.Discrete.Paths.Fan
