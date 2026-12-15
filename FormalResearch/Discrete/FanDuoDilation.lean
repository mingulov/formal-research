import FormalResearch.Discrete.FanDuoForest

/-!
# An attained dilation principle for arbitrary heterogeneous forests

Every universal cap for a star profile with no restrictions on alphabet
or priors is equivalent to a cap on the dilated forest on just two letters,
subject to a free d-star. The latter sharp price is attained, not merely
approached as the density tends to zero.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {X : Type} [Fintype X] [DecidableEq X] {v r : X → ℕ} {C : ℝ}

omit [DecidableEq X] in
theorem duo_interior_min (hd : 2 ≤ d) (hv : ∀ i, d ≤ v i) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ IsMinOn (duoForestMass d v) (Set.Icc (0:ℝ) 1) q := by
  have g : Continuous (duoForestMass d v) := by
    unfold duoForestMass
    fun_prop
  obtain ⟨q,hq,z⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    g.continuousOn
  by_cases a : 1 ≤ duoForestMass d v q
  · refine ⟨1/2,by norm_num,by norm_num,isMinOn_iff.mpr fun y hy => ?_⟩
    exact (duo_forest_le hv (by norm_num) (by norm_num)).trans
      (a.trans (isMinOn_iff.mp z _ hy))
  refine ⟨q,lt_of_le_of_ne hq.1 ?_,lt_of_le_of_ne hq.2 ?_,z⟩
  · intro b
    have h (i : X) : v i ≠ 0 := by have := hv i; omega
    exact a (by simp [← b,duoForestMass,zero_pow (by omega : d ≠ 0),zero_pow (h _)])
  intro b
  exact a (by simp [b,duoForestMass])

theorem duo_forest_attained (hd : 2 ≤ d) (hv : ∀ i, d ≤ v i) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧ Atomic (starCopies 1 d) a duoEquality 1 ∧
      ∀ C, Atomic (profileStars v) a duoEquality C ↔ DuoForest d v C := by
  obtain ⟨q,n,l,z⟩ := duo_interior_min hd hv
  obtain ⟨a,h,b,w,f⟩ := duo_profile_coins hd hv n l
  refine ⟨a,h,b,w,?_⟩
  intro C
  rw [duo_forest_iff hd hv,f]
  constructor
  · exact fun g _ hy => le_trans
      (inv_anti₀ (duo_forest_pos hd v n.le l.le) (isMinOn_iff.mp z _ hy)) g
  exact fun g => g _ ⟨n.le,l.le⟩

theorem duo_dilated_mass (d : ℕ) (hr : ∀ i, 2 ≤ r i) (q : ℝ) :
    duoForestMass d (fun i => d*r i) q = forestBoundary (profileStars r) (q^d) := by
  simp only [profile_boundary hr,duoForestMass,duoCurve,pow_mul]

theorem duo_dilation_iff (hd : 2 ≤ d) (hr : ∀ i, 2 ≤ r i) (C : ℝ) :
    DuoForest d (fun i => d*r i) C ↔ Universal (profileStars r) C := by
  have a (i : X) : d ≤ d*r i := Nat.le_mul_of_pos_right _ (by have := hr i; omega)
  rw [duo_forest_iff hd a,forest_uniform_iff (profile_forest r)]
  constructor
  · rintro w y ⟨n,l⟩
    obtain ⟨q,t,b,e⟩ := wide_choose n l zero_lt_one (show 0 < d by omega)
    rw [one_mul] at e
    rw [e,← duo_dilated_mass _ hr]
    exact (inv_le_iff_one_le_mul₀ (duo_forest_pos hd _ t b)).mp (w _ ⟨t,b⟩)
  rintro w q ⟨n,l⟩
  rw [inv_le_iff_one_le_mul₀ (duo_forest_pos hd _ n l),duo_dilated_mass _ hr]
  exact w _ ⟨pow_nonneg n _,pow_le_one₀ n l⟩

theorem duo_universal_attained (hd : 2 ≤ d) (hr : ∀ i, 2 ≤ r i) :
    ∃ a : Fin 2 → Law Bool, 0 < Paths.density a duoEquality ∧
      Paths.density a duoEquality < 1 ∧ Atomic (starCopies 1 d) a duoEquality 1 ∧
      ∀ C, Atomic (profileStars (fun i => d*r i)) a duoEquality C ↔
        Universal (profileStars r) C := by
  have g (i : X) : d ≤ d*r i := Nat.le_mul_of_pos_right _ (by have := hr i; omega)
  obtain ⟨a,h,b,w,f⟩ := duo_forest_attained hd g
  exact ⟨a,h,b,w,fun C => (f C).trans (duo_dilation_iff hd hr C)⟩

end FormalResearch.Discrete.Paths.Fan
