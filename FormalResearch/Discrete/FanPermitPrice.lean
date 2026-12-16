import FormalResearch.Discrete.FanPermitBox

/-!
# Projecting a cell onto an arbitrary subrectangle
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {X ι : Type} [Fintype X] [Fintype ι]
variable {H : Assignment 2 I V → Prop}

theorem permit_mass (q : Law X) {B D : X → Prop}
    (h : ∀ x, 0 < q.p x → B x → D x) : q.mass B ≤ q.mass D := by
  apply av_support_le
  intro x hx
  by_cases b : B x
  · simp [b,h x hx b]
  · simp [b]; split <;> norm_num

theorem permit_heavy (q : Law X) (B : ι → X → Prop)
    (h : ∀ x, 0 < q.p x → ∃ i, B i x) :
    ∃ i, 0 < q.mass (B i) ∧ 1 ≤ (Fintype.card ι : ℝ) * q.mass (B i) := by
  obtain ⟨x,hx⟩ := q.exists_pos
  obtain ⟨j,_⟩ := h x hx
  obtain ⟨i,_,best⟩ := exists_max_image univ (fun i => q.mass (B i)) ⟨j,mem_univ _⟩
  have u : 1 ≤ (Fintype.card ι : ℝ) * q.mass (B i) := by
    have s : 1 ≤ q.mass (fun x => ∃ i, B i x) := by
      conv_lhs => rw [← q.av_const 1]
      apply av_support_le
      intro x hx
      simp [h x hx]
    refine (s.trans (q.mass_any B)).trans ((sum_le_sum best).trans_eq ?_)
    simp
  exact ⟨i,pos_of_mul_pos_right (zero_lt_one.trans_le u) (by positivity),u⟩

def permitPins (F : Fin 2 → I → V → Prop) (T : Scope 2 I) (z : Assignment 2 I V) :=
  ∀ j i, i ∈ T j → F j i (z j i)

theorem permit_prior (p : Fin 2 → Law V) (F : Fin 2 → I → V → Prop) (T : Scope 2 I) :
    (Paths.prior p).mass (permitPins F T) = ∏ j, ∏ i ∈ T j, (p j).mass (F j i) := by
  refine (block_mass (fun j => block (fun _ : I => p j)) (fun j (x : I → V) => ∀ i, i ∈ T j → F j i (x i))).trans ?_
  apply prod_congr rfl
  intro j _
  let f (i : I) (x : V) := i ∈ T j → F j i x
  refine (block_mass (fun _ : I => p j) f).trans ?_
  rw [← prod_subset (subset_univ (T j)) (f:=fun i => (p j).mass (f i)) ?_]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies]
  · intro i _ h
    simp [f,h,Law.mass,Law.av_const]

theorem permit_price (hp : 0 < P) (pay : permitPay A p P C μ)
    (F : Fin 2 → I → V → Prop) (T : Scope 2 I)
    (good : ∀ z, 0 < μ.p z → H z → permitPins F T z) :
    P^(Paths.price (paths A) T) * μ.mass H ≤ C * ∏ j, ∏ i ∈ T j, (p j).mass (F j i) := by
  rw [← permit_prior]
  refine (mul_le_mul_of_nonneg_left (permit_mass μ good) (pow_nonneg hp.le _)).trans
    (event_compare μ _ T (pay T) _ ?_)
  intro z x eq
  unfold permitPins
  exact ⟨fun g j i hi => (eq j i hi) ▸ g j i hi,fun g j i hi => (eq j i hi).symm ▸ g j i hi⟩

end FormalResearch.Discrete.Paths.Fan
