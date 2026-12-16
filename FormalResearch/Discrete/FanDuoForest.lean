import FormalResearch.Discrete.FanDuoProfile

/-!
# All heterogeneous output profiles with a free starting degree

A single low letter gives a simultaneous lower bound at every degree,
and one equality table attains the whole curve at positive density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {X : Type} [Fintype X] [DecidableEq X] {v r : X → ℕ} {C : ℝ}

theorem duo_simultaneous (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2)
    (w : Atomic (starCopies 1 d) p R 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ ∀ j, d ≤ j → 1-q^d+q^j ≤ starMass j p R := by
  obtain ⟨i,g⟩ := duo_row e t
  refine ⟨tagRatio p R P i,wide_nonneg p R hp _,min_le_left _ _,?_⟩
  have f : 1 ≤ starMass d p R := inverse_feasible zero_lt_one (by rwa [inv_one])
  intro j hj
  rcases hj.eq_or_lt with rfl|a
  · rwa [sub_add_cancel]
  have z := duo_drop hd a hp pl e g
  dsimp only at z
  linarith only [z,f]

theorem duo_all_coins (hd : 2 ≤ d) (n : 0 < q) (l : q < 1) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧ Atomic (starCopies 1 d) a duoEquality 1 ∧
      ∀ j, d ≤ j → starMass j a duoEquality = 1-q^d+q^j := by
  have g : q^d < q := by simpa using duo_powers (by omega : 1 < d) n l
  obtain ⟨a,P,h,b,e,f⟩ := duo_coins (pow_pos n d) g l
  have w : starMass d a duoEquality = 1 := by rw [f _ hd,sub_add_cancel,min_self]
  have u := (single_price hd h b e).2.2
  rw [w,inv_one] at u
  refine ⟨a,h.trans_eq e.symm,e.trans_lt b,u,?_⟩
  intro j hj
  rw [f _ (hd.trans hj),min_eq_right]
  linarith only [pow_le_pow_of_le_one n.le l.le hj]

theorem duo_profile_coins (hd : 2 ≤ d) (hv : ∀ i, d ≤ v i) (n : 0 < q) (l : q < 1) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧ Atomic (starCopies 1 d) a duoEquality 1 ∧
      ∀ C, Atomic (profileStars v) a duoEquality C ↔ (duoForestMass d v q)⁻¹ ≤ C := by
  obtain ⟨a,h,b,w,f⟩ := duo_all_coins hd n l
  refine ⟨a,h,b,w,?_⟩
  intro C
  have g : (∏ i, starMass (v i) a duoEquality) = duoForestMass d v q :=
    prod_congr rfl fun i _ => f _ (hv i)
  rw [profile_tariff (fun i => hd.trans (hv i)) h b rfl,g]

theorem duo_forest_iff (hd : 2 ≤ d) (hv : ∀ i, d ≤ v i) (C : ℝ) :
    DuoForest d v C ↔ ∀ q ∈ Set.Icc (0:ℝ) 1, (duoForestMass d v q)⁻¹ ≤ C := by
  constructor
  · intro j
    have y (q : ℝ) (n : 0 < q) (l : q < 1) : (duoForestMass d v q)⁻¹ ≤ C := by
      obtain ⟨a,h,b,w,f⟩ := duo_profile_coins hd hv n l
      exact (f C).mp (j (by simp) h b w)
    have a : 1 ≤ C := by
      obtain ⟨a,h,b,w,_⟩ := duo_profile_coins hd hv (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      exact cap_ge_one (j (by simp) h b w)
    rintro q ⟨n,l⟩
    rcases n.eq_or_lt with rfl|n
    · have h (i : X) : v i ≠ 0 := by have := hv i; omega
      simpa [duoForestMass,zero_pow (by omega : d ≠ 0),zero_pow (h _)] using a
    rcases l.eq_or_lt with rfl|l
    · simpa [duoForestMass] using a
    exact y _ n l
  intro j V _ p R t hp pl w
  obtain ⟨q,n,l,z⟩ := duo_simultaneous hd hp pl rfl t w
  rw [profile_tariff (fun i => hd.trans (hv i)) hp pl rfl]
  refine le_trans (inv_anti₀ (duo_forest_pos hd v n l) ?_) (j _ ⟨n,l⟩)
  · exact prod_le_prod (fun i _ => add_nonneg (sub_nonneg.mpr (pow_le_one₀ n l))
      (pow_nonneg n _)) (fun i _ => z _ (hv i))

end FormalResearch.Discrete.Paths.Fan
