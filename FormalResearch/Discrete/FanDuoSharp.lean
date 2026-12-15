import FormalResearch.Discrete.FanDuoCoin

/-!
# An exact price theorem with a genuine attaining law

A binary equality relation, unlike the sparse limiting OR family,
attains the sharp comparison subject to a unit starting price.
Every stated cap controls all cylinders simultaneously.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

theorem duo_attains (hd : 2 ≤ d) (hk : d < k) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧
      (∀ j, 1 ≤ j → j ≤ d → Atomic (starCopies 1 j) a duoEquality 1) ∧
      ∀ C, Atomic (starCopies 1 k) a duoEquality C ↔ (freeRetention d k)⁻¹ ≤ C := by
  let q := freeArg d k
  obtain ⟨v,l,_⟩ := free_arg hd hk
  have g : q^d < q := by simpa using duo_powers (by omega : 1 < d) v l
  obtain ⟨a,P,h,b,e,f⟩ := duo_coins (pow_pos v d) g l
  have y := hd.trans hk.le
  have z : starMass d a duoEquality = 1 := by rw [f _ hd,sub_add_cancel,min_self]
  have i : starMass k a duoEquality = freeRetention d k := by
    rw [f _ y]
    exact min_eq_right (free_retained hd hk).2.le
  have j := (single_price hd h b e).2.2
  rw [z,inv_one] at j
  refine ⟨a,h.trans_eq e.symm,e.trans_lt b,?_,?_⟩
  · intro j' t u
    exact star_mono (Fan.one_copy (by omega : 0 < d)) (Fan.one_copy (by omega : 0 < j'))
      (by rw [copies_active,copies_active]; exact u) (h.trans_eq e.symm) j
  intro C
  rw [star_exp y h b e,logTariff,i,exp_neg,exp_log (free_retained hd hk).1]

def DuoUnit (d k : ℕ) (C : ℝ) :=
  ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
    Fintype.card V ≤ 2 → 0 < Paths.density p R → Paths.density p R < 1 →
    Atomic (starCopies 1 d) p R 1 → Atomic (starCopies 1 k) p R C

theorem duo_unit_iff (hd : 2 ≤ d) (hk : d < k) (C : ℝ) :
    DuoUnit d k C ↔ (freeRetention d k)⁻¹ ≤ C := by
  constructor
  · intro j
    obtain ⟨a,h,t,v,w⟩ := duo_attains hd hk
    exact (w _).mp (j (by simp) h t (v _ (by omega) le_rfl))
  intro b V _ p R l hp pl f
  have g := hd.trans hk.le
  have s := (single_price g hp pl rfl).1
  rw [star_exp g hp pl rfl,logTariff,exp_neg,exp_log s]
  exact ((inv_le_inv₀ s (free_retained hd hk).1).mpr
    (duo_free_bound hd hk hp pl rfl l f)).trans b

theorem duo_gap (hd : 2 ≤ d) (hk : d < k) :
    (freeRetention d k)⁻¹ < weightedPeak 2 d k := by
  let q := freeArg d k
  obtain ⟨p,l,_⟩ := free_arg hd hk
  have i : q^d < q := by simpa using duo_powers (by omega : 1 < d) p l
  have f : (freeRetention d k)⁻¹ < duoRatio d k q := by
    rw [← one_div,duoRatio,div_lt_div_iff₀ (free_retained hd hk).1 (duo_pos _ p.le l.le)]
    change 1*(1-q+q^k) < (1-q+q^d)*(1-q^d+q^k)
    have g : q^k < q^d := duo_powers hk p l
    linarith only [mul_pos (sub_pos.mpr i) (sub_pos.mpr g)]
  obtain ⟨y,a,t⟩ := weighted_mem (duo_lower hd hk p l f)
  exact t.trans_le (le_csSup (weighted_ceiling 2 hd hk) a)

end FormalResearch.Discrete.Paths.Fan
