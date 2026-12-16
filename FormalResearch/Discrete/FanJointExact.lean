import FormalResearch.Discrete.FanJointRegion

/-!
# An exact two-coordinate replacement theorem

The fixed equality relation, equipped with suitable independent coins,
simultaneously realizes every feasible pair of binary star prices, including
the unit cases. The new density is positive and need not equal the old one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

theorem joint_sufficient (hd : 2 ≤ d) (hk : d < k) (v : JointPair d k s t) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧ starMass d a duoEquality = s ∧
      starMass k a duoEquality = t := by
  have g := hd.trans hk.le
  rcases v with ⟨rfl,rfl⟩|⟨q,n,l,z,b,e⟩
  · have n : (0:ℝ) < 1/2 := by norm_num
    have l : (1:ℝ)/2 < 1 := by norm_num
    have u : (1/2:ℝ)^k < 1/2 := by simpa using duo_powers (by omega : 1 < k) n l
    obtain ⟨a,P,h,w,y,f⟩ := duo_coins (pow_pos n k) u l
    refine ⟨a,h.trans_eq y.symm,y.trans_lt w,?_,?_⟩
    · rw [f _ hd,min_eq_left]
      linarith only [duo_powers hk n l]
    rw [f _ g,sub_add_cancel,min_self]
  let x := 1-s+q^d
  have r : 0 < x := add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (pow_pos n _)
  have f : x < q := by unfold x; unfold duoCurve at z; linarith
  obtain ⟨a,P,h,w,y,m⟩ := duo_coins r f l
  refine ⟨a,h.trans_eq y.symm,y.trans_lt w,?_,?_⟩
  · rw [m _ hd,show 1-x+q^d = s by unfold x; ring,min_eq_right b]
  rw [m _ g,show 1-x+q^k = t by unfold x; linarith only [e],min_eq_right]
  linarith only [duo_powers hk n l,e,b]

def JointPrices (d k : ℕ) (u v : ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    Fintype.card V ≤ 2 ∧ 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
    pointPrice (starCopies 1 d) p R = u ∧ pointPrice (starCopies 1 k) p R = v

theorem joint_prices_iff (hd : 2 ≤ d) (hk : d < k) (u v : ℝ) :
    JointPrices d k u v ↔ JointPair d k u⁻¹ v⁻¹ := by
  have g := hd.trans hk.le
  constructor
  · rintro ⟨V,_,p,R,c,n,l,rfl,rfl⟩
    rw [(single_price hd n l rfl).2.1,(single_price g n l rfl).2.1,inv_inv,inv_inv]
    exact joint_necessary hd hk n l rfl c
  intro t
  obtain ⟨a,n,l,f,h⟩ := joint_sufficient hd hk t
  refine ⟨Bool,inferInstance,a,duoEquality,by simp,n,l,?_,?_⟩
  · rw [(single_price hd n l rfl).2.1,f,inv_inv]
  rw [(single_price g n l rfl).2.1,h,inv_inv]

theorem joint_replacement (hd : 2 ≤ d) (hk : d < k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧
      ∀ j, j = d ∨ j = k → ∀ C, Atomic (starCopies 1 j) a duoEquality C ↔
        Atomic (starCopies 1 j) p R C := by
  obtain ⟨a,n,l,f,h⟩ := joint_sufficient hd hk (joint_necessary hd hk hp pl e t)
  refine ⟨a,n,l,?_⟩
  intro j hj C
  have z : 2 ≤ j := by omega
  have m : starMass j a duoEquality = starMass j p R := by
    rcases hj with rfl|rfl <;> assumption
  rw [star_exp z n l rfl,star_exp z hp pl e,logTariff,logTariff,m]

end FormalResearch.Discrete.Paths.Fan
