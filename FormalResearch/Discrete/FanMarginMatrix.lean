import FormalResearch.Discrete.FanMarginCharge

/-!
# One-law-per-row packing

Package the mixed pin inequalities and later-only inequality into
the same unnormalized matrix. Unused rows have zero assigned mass.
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


theorem single_matrix {G : V → V → Prop} {w : Law V} {h : V → ℝ} {σ : V → Law (I → V)}
    (hp : 0 < P) (hs : GoodBatch J G h σ) (wt : P*W ≤ ∑ i, h i)
    (k : ∀ S ⊆ J, ∀ x, (∀ i, h i*leafCost P (σ i) S x ≤ w.p i*leafPrior β S x) ∧
      ∑ i, h i*leafCost P (σ i) S x ≤ P*leafPrior β S x) : Prepaid β G J P W w.p := by
  refine matrix_prepaid hp hs (l:=fun _ => 0) (ρ:=σ) ?_ ?_ ?_
  · exact fun _ => ⟨le_rfl,fun t => False.elim (lt_irrefl _ t)⟩
  · simpa using wt
  intro S hs x
  simpa only [zero_mul,add_zero] using k S hs x

def sixPlans (β : Law (Fin 6)) (σ ρ χ : Law (I → Fin 6)) : Fin 6 → Law (I → Fin 6) :=
  ![σ,iid I (restrictLaw β commonSix),ρ,χ,σ,σ]

def sixCharges (d : ℕ) (P q a τ u : ℝ) :=
  let v := τ*escapeWeight d P q u
  sixWeights a (P*q^d) v v 0 0

def spreadOffer (d : ℕ) (P q a τ u : ℝ) :=
  a/P + q^d + 2*τ/P * escapeWeight d P q u

theorem six_total_offer (d : ℕ) (hp : 0 < P) (q a τ u : ℝ) :
    P * spreadOffer d P q a τ u = ∑ i, sixCharges d P q a τ u i := by
  rw [spreadOffer,sixCharges,six_total]
  field_simp
  ring

theorem six_batch (hd : 2 ≤ J.card) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (qn : 0 < q) {σ ρ χ : Law (I → Fin 6)}
    (y : GoodRow J firstSix ρ) (z : GoodRow J lastSix χ) :
    GoodBatch J spreadSix (sixCharges J.card P q a τ u) (sixPlans (lateSix s) σ ρ χ) := by
  have n : 0 < (lateSix s).mass commonSix :=
    (late_six_degrees s).1.symm ▸ mul_pos g.1 qn
  have x : GoodRow J commonSix (iid I (restrictLaw (lateSix s) commonSix)) := by
    intro w hw j _
    exact ((restrict_pos n (w j)).mp (block_support hw j)).2
  have k := mul_pos g.2.2.1 (escape_pos hd g.1 s)
  intro j
  fin_cases j
  · exact ⟨g.2.1.le,fun _ _ _ _ _ => trivial⟩
  · exact ⟨(mul_pos g.1 (pow_pos qn _)).le,fun _ => x⟩
  · exact ⟨k.le,fun _ => y⟩
  · exact ⟨k.le,fun _ => z⟩
  · exact ⟨le_rfl,fun v => False.elim (lt_irrefl _ v)⟩
  · exact ⟨le_rfl,fun v => False.elim (lt_irrefl _ v)⟩
end FormalResearch.Discrete.Paths.Fan
