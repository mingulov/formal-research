import FormalResearch.Discrete.FanJointTest

/-!
# At most two observable degrees allow a fixed binary support

A pair can always use equality. Three tests, even with arbitrary gaps,
force incompatible support conditions from two explicit rational curves.
The same dichotomy holds simultaneously for every forest built from
the allowed degrees.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {S : Finset ℕ}

theorem joint_forbidden (g : ∀ j ∈ S, 2 ≤ j) (t : 2 < S.card)
    (h : Fintype.card V ≤ 2) : ¬ JointUniversal R S := by
  intro u
  obtain ⟨d,k,m,i,j,w,hk,hm⟩ := joint_test_triple t
  have r : JointSignal (2/3) (2/3) (2/3) := by constructor <;> norm_num
  have f : JointFull R := by
    by_contra v
    have := (joint_tests_force u h (g _ i) hk hm i j w r (by norm_num)).1 v
    norm_num at this
  have q : JointSignal (5/7) 1 (1/2) := by constructor <;> norm_num
  have := (joint_tests_force u h (g _ i) hk hm i j w q (by norm_num)).2 f rfl
  norm_num at this

theorem joint_universal_iff (g : ∀ j ∈ S, 2 ≤ j) :
    (∃ (V : Type) (_ : Fintype V) (R : (Fin 2 → V) → Prop),
      Fintype.card V ≤ 2 ∧ JointUniversal R S) ↔ S.card ≤ 2 := by
  constructor
  · rintro ⟨V,_,R,c,h⟩
    exact le_of_not_gt (fun z => joint_forbidden g z c h)
  exact fun t => ⟨Bool,inferInstance,duoEquality,by simp,joint_two_tests g t⟩

def JointFamilies (R : (Fin 2 → V) → Prop) (S : Finset ℕ) :=
  ∀ {U : Type} [Fintype U] {w : Fin 2 → Law U} {G : (Fin 2 → U) → Prop},
    Fintype.card U ≤ 2 → 0 < Paths.density w G → Paths.density w G < 1 →
    ∃ p : Fin 2 → Law V, 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (D : Pattern 2 I E),
        DisjointStars D → (∀ i, 2 ≤ (children D i).card → (children D i).card ∈ S) →
        ∀ C, Atomic D p R C ↔ Atomic D w G C

theorem joint_families (R : (Fin 2 → V) → Prop) (S : Finset ℕ) :
    JointFamilies R S ↔ JointUniversal R S := by
  constructor
  · intro h U _ w G c n l
    obtain ⟨p,hp,pl,f⟩ := h c n l
    refine ⟨p,hp,pl,?_⟩
    intro j hj
    apply f _ (copies_forest _ _)
    intro i
    rcases i with x|x
    · rw [copies_active]; exact fun _ => hj
    simp [copies_dummy]
  intro h U _ w G c n l
  obtain ⟨p,hp,pl,f⟩ := h c n l
  refine ⟨p,hp,pl,?_⟩
  intro I E _ _ D y z C
  have e (j : ℕ) (u : j ∈ S) (hj : 2 ≤ j) : starMass j p R = starMass j w G := by
    have r : pointPrice (starCopies 1 j) p R = pointPrice (starCopies 1 j) w G := by
      unfold pointPrice
      congr 1
      ext C'
      exact f _ u C'
    rwa [(single_price hj hp pl rfl).2.1,(single_price hj n l rfl).2.1,inv_inj] at r
  have v (i : I) : degreeTax p R (children D i).card = degreeTax w G (children D i).card := by
    unfold degreeTax logTariff
    split
    next hj => rw [e _ (z i hj) hj]
    rfl
  rw [forest_tariff y le_rfl hp pl rfl,forest_tariff y le_rfl n l rfl,
    ← degree_histogram _ le_rfl,← degree_histogram _ le_rfl,sum_congr rfl fun i _ => v i]

theorem joint_families_iff (g : ∀ j ∈ S, 2 ≤ j) :
    (∃ (V : Type) (_ : Fintype V) (R : (Fin 2 → V) → Prop),
      Fintype.card V ≤ 2 ∧ JointFamilies R S) ↔ S.card ≤ 2 := by
  simp only [joint_families]
  exact joint_universal_iff g

end FormalResearch.Discrete.Paths.Fan
