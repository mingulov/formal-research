import FormalResearch.Discrete.FanPremiumChord

/-!
# Adding up all low-row charges

An unused portion of the budget is available on every pin.
The portion funded by redraws is used only on compatible pins.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


theorem low_batch (hd : 2 ≤ J.card) (hp : 0 < P) (rn : 0 ≤ r) (rl : r ≤ 1) (bn : 0 ≤ B)
    (ls : ∀ i, l i = 0 ∨ (0 < l i ∧ degrees β G i < P))
    (e : ∀ i, r*l i*(1-(degrees β G i/P)^J.card) ≤ θ.p i * (B+z)) :
    ∃ L : V → ℝ, ∃ ρ : V → Law (I → V), GoodBatch J G L ρ ∧
      (∑ i, L i) = r*lowMoment l (degrees β G) J.card P ∧ ∀ S ⊆ J, ∀ x,
      (∀ i, L i * leafCost P (ρ i) S x ≤ l i * leafPrior β S x) ∧
      (∑ i, L i * leafCost P (ρ i) S x) ≤
        ((∑ i, L i) + B + compatible θ G S x * ((S.card:ℝ)/J.card) * z) *
          leafPrior β S x := by
  let L (i : V) := r*l i*(degrees β G i/P)^J.card
  let ρ (i : V) := iid I (restrictLaw β (G i))
  have h (i : V) : 0 ≤ L i ∧ (0 < L i → GoodRow J (G i) (ρ i)) := by
    rcases ls i with f|⟨u,v⟩
    · simp [L,f]
    · refine ⟨mul_nonneg (mul_nonneg rn u.le)
        (pow_nonneg (div_nonneg (Law.mass_nonneg _ _) hp.le) _),?_⟩
      have g := (low_discount (F:=G i) (β:=β) (S:=(∅:Finset I)) hd (by simp) hp v
        (θ.nn i) (mul_nonneg rn u.le) bn (e i) (fun _ => i)).1
      exact fun t x hx j _ => g t x hx j (mem_univ _)
  refine ⟨L,ρ,h,?_,?_⟩
  · simp only [L,lowMoment,mul_assoc,← mul_sum]
  intro S hs x
  let f (i : V) := if acceptsPin (G i) S x then (1:ℝ) else 0
  have t (i : V) :
      L i * leafCost P (ρ i) S x ≤ l i * leafPrior β S x ∧
      L i * leafCost P (ρ i) S x ≤ (L i + θ.p i * B +
        θ.p i * f i * ((S.card:ℝ)/J.card) * z) * leafPrior β S x := by
    rcases ls i with h|⟨u,v⟩
    · have n : 0 ≤ θ.p i * (B+z) := by simpa [h] using e i
      have a : (S.card:ℝ)/J.card ≤ 1 :=
        (div_le_one (by positivity : (0:ℝ) < J.card)).mpr (Nat.cast_le.mpr (card_le_card hs))
      simp only [L,h,mul_zero,zero_mul,zero_add,le_refl,true_and]
      refine mul_nonneg ?_ (leaf_nonneg _ _ _)
      unfold f
      split
      · rw [mul_one]
        linarith only [mul_nonneg (sub_nonneg.mpr a) (mul_nonneg (θ.nn i) bn),
          mul_nonneg (by positivity : (0:ℝ) ≤ S.card/(J.card:ℝ)) n]
      · simp [mul_nonneg (θ.nn i) bn]
    obtain ⟨_,m,g⟩ := low_discount (F:=G i) (β:=β) hd (card_le_card hs) hp v
      (θ.nn i) (mul_nonneg rn u.le) bn (e i) x
    exact ⟨m.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left u.le rl)
      (leaf_nonneg _ _ _)),g⟩
  refine ⟨fun i => (t i).1,?_⟩
  have k := sum_le_sum (s:=univ) (fun i _ => (t i).2)
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
    Law.total,one_mul] at k
  exact k
end FormalResearch.Discrete.Paths.Fan
