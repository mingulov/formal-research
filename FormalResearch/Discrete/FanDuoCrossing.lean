import FormalResearch.Discrete.FanDuoShift

/-!
# An exact crossing and a simultaneous strict improvement

The replacement is always a binary equality law. At a chosen pivot it
can preserve the exact cap while lowering all earlier prices and raising
all later ones weakly. Without a pivot requirement a single replacement
strictly increases every price and every ratio at once.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

theorem duo_crossing (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧
      pointPrice (starCopies 1 d) a duoEquality = pointPrice (starCopies 1 d) p R ∧
      (∀ j, 2 ≤ j → j ≤ d → ∀ C, Atomic (starCopies 1 j) p R C →
        Atomic (starCopies 1 j) a duoEquality C) ∧
      (∀ j, d ≤ j → ∀ C, Atomic (starCopies 1 j) a duoEquality C →
        Atomic (starCopies 1 j) p R C) := by
  obtain ⟨q,s⟩ := duo_margin hp pl e t
  obtain ⟨x,n,l,f,g,v⟩ := duo_shift_at hd hp pl e s
  obtain ⟨a,Q,h,b,y,m⟩ := duo_coins n l s.small
  refine ⟨a,h.trans_eq y.symm,y.trans_lt b,?_,?_,?_⟩
  · rw [(single_price hd h b y).2.1,(single_price hd hp pl e).2.1,m _ hd,← v,
      min_eq_right (star_copy_value hd hp pl e).2.1]
  · intro j i r C w
    have z := (single_price i hp pl e).1
    have u := (single_price i h b y).1
    rw [star_exp i hp pl e,logTariff,exp_neg,exp_log z] at w
    rw [star_exp i h b y,logTariff,exp_neg,exp_log u,m _ i]
    exact (inv_anti₀ z (f _ i r)).trans w
  intro j r C w
  have i := hd.trans r
  have z := (single_price i hp pl e).1
  have u := (single_price i h b y).1
  have k : starMass j a duoEquality ≤ starMass j p R := by
    rw [m _ i]
    exact (min_le_right _ _).trans (g _ r)
  rw [star_exp i h b y,logTariff,exp_neg,exp_log u] at w
  rw [star_exp i hp pl e,logTariff,exp_neg,exp_log z]
  exact (inv_anti₀ u k).trans w

theorem duo_strict_shift (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (s : DuoMargin p R q) :
    ∃ y : ℝ, 0 < y ∧ y < q ∧ ∀ j, 2 ≤ j → 1-y+q^j < starMass j p R := by
  obtain ⟨x,n,l,_,g,_⟩ := duo_shift_at le_rfl hp pl e s
  obtain ⟨y,v,w⟩ := exists_between l
  exact ⟨y,n.trans v,w,fun j hj => lt_of_lt_of_le
    (add_lt_add_left (sub_lt_sub_left v _) _) (g _ hj)⟩

theorem duo_no_maximal (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧
      (∀ j, 2 ≤ j → pointPrice (starCopies 1 j) p R <
        pointPrice (starCopies 1 j) a duoEquality) ∧
      ∀ j k, 2 ≤ j → j < k → starContrast p R j k < starContrast a duoEquality j k := by
  obtain ⟨q,s⟩ := duo_margin hp pl e t
  obtain ⟨x,n,l,g⟩ := duo_strict_shift hp pl e s
  obtain ⟨a,Q,h,b,y,m⟩ := duo_coins n l s.small
  have f (j : ℕ) (hj : 2 ≤ j) : starMass j a duoEquality = 1-x+q^j := by
    rw [m _ hj,min_eq_right ((g _ hj).le.trans (star_copy_value hj hp pl e).2.1)]
  have w (j : ℕ) (hj : 2 ≤ j) : starMass j a duoEquality < starMass j p R := by
    rw [f _ hj]
    exact g _ hj
  refine ⟨a,h.trans_eq y.symm,y.trans_lt b,?_,?_⟩
  · intro j hj
    rw [(single_price hj hp pl e).2.1,(single_price hj h b y).2.1]
    exact inv_strictAnti₀ (single_price hj h b y).1 (w _ hj)
  intro j k hj hk
  have v := hj.trans hk.le
  have u := (single_price v h b y).1
  rw [contrast_retained hj v hp pl e,contrast_retained hj v h b y,
    div_lt_div_iff₀ (single_price v hp pl e).1 u]
  have i := mul_le_mul_of_nonneg_right (s.shift j k hj hk.le) u.le
  have o := mul_lt_mul_of_pos_left (w k v) (sub_pos.mpr (duo_powers hk s.pos s.small))
  rw [f _ hj,f _ v]
  rw [f _ v] at i o
  linarith only [i,o]

end FormalResearch.Discrete.Paths.Fan
