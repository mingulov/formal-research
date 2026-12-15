import FormalResearch.Discrete.FanTwinLaws

/-!
# Pairing the two high-row redraws

The fraction of compatible ordinary lows is a half-integer.
Any nonempty all-exclusive pin excludes the second low.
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


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


def selector : Law (Fin 4) :=
  ⟨quadWeights 0 (1/2) (1/2) 0,quad_nonneg le_rfl (by norm_num) (by norm_num) le_rfl,
    by rw [quad_sum]; norm_num⟩

def permits (F : V → Prop) (S : Finset I) (x : I → V) : ℝ :=
  if acceptsPin F S x then 1 else 0

def matchShare (S : Finset I) (x : I → Fin 4) :=
  (permits sideA S x + permits sideB S x)/2

omit [Fintype I] [DecidableEq I] in
theorem share_compatible (S : Finset I) (x : I → Fin 4) :
    compatible selector crossed S x = matchShare S x := by
  have a : crossed 1 = sideA := by funext y; simp [crossed,show (1:Fin 4) ≠ 2 by decide]
  have b : crossed 2 = sideB := by funext y; simp [crossed]
  rw [compatible,Law.mass,Law.av,Fin.sum_univ_four]
  simp only [a,b,show selector.p 0 = 0 from rfl,show selector.p 1 = 1/2 from rfl,
    show selector.p 2 = 1/2 from rfl,show selector.p 3 = 0 from rfl,matchShare,permits]
  ring

omit [Fintype I] [DecidableEq I] in
theorem share_margin (S : Finset I) (x : I → Fin 4) :
    0 ≤ matchShare S x ∧ matchShare S x ≤ 1 ∧
    (acceptsPin (fun i => i = (1:Fin 4)) S x → S.card = 0 ∨ matchShare S x ≤ 1/2) := by
  rw [← share_compatible]
  refine ⟨Law.mass_nonneg _ _,Law.mass_one _ _,?_⟩
  intro t
  rcases Nat.eq_zero_or_pos S.card with k|k
  · exact Or.inl k
  obtain ⟨i,hi⟩ := card_pos.mp k
  have g : ¬acceptsPin sideB S x := fun v => by
    have z := v i hi
    rw [t i hi] at z
    exact (by unfold sideB; decide : ¬sideB 1) z
  rw [share_compatible,matchShare,permits,permits,if_neg g]
  right
  split <;> norm_num

theorem twin_credit (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1) (g : Room J.card P q a)
    (s : η₄.mass sideA = P*q) (t : η₄.mass sideB = P*q) :
    ∃ ν : Law (I → Fin 4), ∀ S ⊆ J, ∀ x,
      leafCost P ν S x ≤ leafPrior η₄ S x * (1-(S.card:ℝ)/J.card * matchShare S x) := by
  have l (i) (v : 0 < selector.p i) : η₄.mass (crossed i) < P := by
    have n : i ≠ 0 := by intro h; rw [h,show selector.p 0 = 0 from rfl] at v; exact lt_irrefl _ v
    rw [(rows_four η₄ s t i).2,if_neg n]
    exact mul_lt_of_lt_one_right hp g.2.1
  have e : η₄.mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  obtain ⟨ν,_,k⟩ := pooled_credit hd hp pl l (pl.le.trans_eq e.symm)
  refine ⟨ν,?_⟩
  intro S hs x
  have m := k S hs x
  rwa [e,full_redraw hp pl g,mul_one,share_compatible] at m
end FormalResearch.Discrete.Paths.Fan
