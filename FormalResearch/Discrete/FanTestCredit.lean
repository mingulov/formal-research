import FormalResearch.Discrete.FanTestAssignment

/-!
# Exempt rows: redraw and loud conditioning

The high row avoids full common words by a mandatory
redraw. Every loud row can instead condition all leaves
on accepted outside letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}



variable [DecidableEq X] {Ω Λ : Finset X} {ξ₀ : Law (X → TestLetter I)}
variable {pick : (X → TestLetter I) → TestLetter I}
variable {extra : TestLetter I → Law (X → TestLetter I)}

def tagExtra (a b : I) (Ω : Finset X) (T : TestLetter I → Law (X → TestLetter I)) :=
  BaseCredit (tagLater a b) Ω (inCommon a b) (1/3) (T (.inl 0)) ∧
  (∀ i, exemptType a b i → GoodRow Ω (twoTable a b 1 i) (T i)) ∧
  (∀ i, exemptType a b i → ∀ S ⊆ Ω, ∀ x,
    leafCost (1/3) (T i) S x ≤ leafPrior (tagLater a b) S x) ∧
  (∀ i, exemptType a b i → ∀ x, acceptsPin (inCommon a b) Ω x →
    leafCost (1/3) (T i) Ω x = 0)

theorem no_common_iid {μ : Law (I → V)} (e : J.Nonempty)
    (u : GoodRow J (fun y => H y ∧ ¬F y) μ) {x : I → V} (t : acceptsPin F J x) :
    leafCost P μ J x = 0 := by
  have z : μ.mass (onSet J x) = 0 := by
    unfold Law.mass
    refine Eq.trans ?_ (μ.av_const 0)
    apply Law.av_congr
    intro w b
    obtain ⟨j,l⟩ := e
    exact if_neg (fun y : onSet J x w => (u w b j l).2 ((y _ l).symm ▸ t j l))
  rw [leafCost,z,mul_zero]

theorem tag_credit (h : a₁ ≠ a₂) (w : Ω.card = 2) :
    ∃ T, tagExtra a₁ a₂ Ω T := by
  have p : (0:ℝ) < 1/3 := by norm_num
  have l : (1:ℝ)/3 < 1 := by norm_num
  have g : (tagLater a₁ a₂).mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  have z : (tagLater a₁ a₂).mass (inCommon a₁ a₂) < 1/3 := by rw [later_common h]; norm_num
  obtain ⟨σ,_,m⟩ := credit_row (J:=Ω) w.ge p l z (l.le.trans_eq g.symm)
  have f : ¬FullMixed Ω.card (1/3) := by norm_num [w,FullMixed]
  have r : BaseCredit (tagLater a₁ a₂) Ω (inCommon a₁ a₂) (1/3) σ := by
    intro S s x
    have t := m S s x
    rwa [g,flip_redraw w.ge p l f,mul_one] at t
  let L (i : TestLetter I) (y : TestLetter I) :=
    twoTable a₁ a₂ 1 i y ∧ ¬inCommon a₁ a₂ y
  let T (i : TestLetter I) := if i=.inl 0 then σ else iid X (restrictLaw (tagLater a₁ a₂) (L i))
  have o : T (.inl 0) = σ := if_pos rfl
  have j (i : TestLetter I) (u : exemptType a₁ a₂ i) (n : i ≠ .inl 0) :
      GoodRow Ω (L i) (T i) ∧ ∀ S x,
        leafCost (1/3) (T i) S x ≤ leafPrior (tagLater a₁ a₂) S x := by
    dsimp only [T]
    rw [if_neg n]
    apply direct_row p
    rcases i with i|⟨k,y⟩
    · exact False.elim (n (congrArg Sum.inl u))
    exact loud_degree a₁ a₂ k y u
  refine ⟨T,by rwa [o],?_,?_,?_⟩
  · intro i u
    by_cases n : i = .inl 0
    · subst i; exact fun _ _ _ _ => trivial
    exact fun y v k b => ((j i u n).1 y v k b).1
  · intro i u S s x
    by_cases n : i = .inl 0
    · rw [n,o]
      exact credit_cap r s x
    exact (j i u n).2 S x
  intro i u x a
  by_cases n : i = .inl 0
  · rw [n,o]
    have t := r Ω (Subset.refl _) x
    norm_num [w,permits,a] at t
    exact le_antisymm t (mul_nonneg (pow_nonneg p.le _) (Law.mass_nonneg _ _))
  exact no_common_iid (card_pos.mp (by omega)) (j i u n).1 a
end FormalResearch.Discrete.Paths.Fan
