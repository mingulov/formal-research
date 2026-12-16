import FormalResearch.Discrete.FanPhaseTilt

/-!
# Long-row pressure with a variable earlier pin set
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {t ε : ℝ}

theorem phase_raw_load (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U)
    (hj : parents A j = W) (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (n : 0 < δ) (l : δ ≤ 1/16)
    (v : FiniteAt A (3*m) P C) (wide : 8*C/(δ*P*ε) ≤ (W.card:ℝ))
    (an : 0 ≤ α) (al : α ≤ 1) (ag : α ≤ γ) (ha : h*α = P*(1+2*ε))
    (gap : (S.card:ℝ)/m ≤ (γ-α)*α^(J.card-1))
    (ht : 1 < t) (gt : γ*t ≤ 1) (f : h*γ^2*t ≤ P) (y : (m:ℝ) ≤ t^S.card) :
    phasePrice J.card U.card W.card m P ≤ phaseLoad J.card C P ε := by
  have w : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨i,hw⟩
  let β := 4*C/((W.card:ℝ)*ε)
  have a : 0 ≤ β := by unfold β; positivity
  have b : (W.card:ℝ)*(β*ε) = 4*C := by
    change (W.card:ℝ)*(4*C/((W.card:ℝ)*ε)*ε)=_
    field_simp
  have z : 2*β ≤ δ*P := by
    unfold β
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp wide]
  have u : β ≤ 1/2 := by nlinarith only [z,l,pl,n]
  exact phase_unlock (card_pos.mpr ne) hp e b
    (phase_integrate r ne s hj hi hw hp pl hn hh o e c k a u z v b.ge
      an al ag ha gap ht gt f y)

omit [NeZero m] in
theorem phase_ternary_load (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1/2) (c : 1 ≤ C)
    (n : 0 < δ) (l : δ ≤ 1/16) (z : C*δ ≤ 1/8)
    (v : FiniteAt A 3 P C) (b : m ≤ k) :
    phasePrice J.card U.card W.card m P ≤ (4*C/(δ*P/2*δ))^J.card*(k:ℝ)^(J.card-1) := by
  obtain ⟨u,hu⟩ := ne
  have w : 1 ≤ (parents A u ∩ parents A j).card := by
    rw [r u hu,hj]
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hw⟩⟩
  have y := phase_plain hp pl c n l z v w
  rw [r u hu,hj] at y
  rw [phasePrice]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) y _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr b) _)
    (by positivity) (by positivity)

end FormalResearch.Discrete.Paths.Fan
