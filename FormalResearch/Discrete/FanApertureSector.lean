import FormalResearch.Discrete.FanApertureDemand

/-!
# Below one half the hub controls both later supports
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {f : FiniteTable m} {Y H : FiniteLetter m → Prop}
variable {q v : Law (Fin 3)}

def apertureWidth (P Q : ℝ) (a b : ℕ) := if P ≤ Q then b else a

theorem aperture_no_low (hp : 0 < P) (c : 1 ≤ C) (u : q.mass (fun r => r ≠ 2) = L)
    (b : P^a ≤ C*((finiteSplit m q).mass (permitFibre (finiteRel f) Y))^a)
    (w : C*(L/P)^a ≤ 1/4) : ∀ y, Y y → y.1 = 0 := by
  intro y t
  by_contra h
  have g : (finiteSplit m q).mass (permitFibre (finiteRel f) Y) ≤ L := by
    rw [← u,← finite_first m]
    apply Law.mass_le
    intro x s
    simpa [finiteRel,sides,h] using s y t
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _)] at w
  have k := b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Law.mass_nonneg _ _) g a) (zero_le_one.trans c))
  linarith only [k,w,pow_pos hp a]

theorem aperture_forced (hp : 0 < P) (c : 1 ≤ C)
    (u : q.mass (fun r => r ≠ 2) = L)
    (g : ApertureDemand (sides (finiteSplit m q) (finiteSplit m v)) (finiteRel f) P C a b Y H)
    (w : C*(L/P)^(apertureWidth P Q a b) ≤ 1/4)
    (o : P ≤ Q → C*q.p 0 < P) : ∀ y, Y y → y.1 = 0 := by
  unfold apertureWidth at w
  split at w
  · have hh := aperture_no_low hp c u g.long w
    have hn : ∃ t, H t := by
      by_contra! p
      have m' : P^b ≤ C*(finiteSplit m v).mass H := g.hub
      rw [Law.mass_empty _ p,mul_zero] at m'
      exact (pow_pos hp _).not_ge m'
    obtain ⟨t,ht⟩ := hn
    intro y hy
    by_contra n
    have d : (finiteSplit m q).mass
        (fun x => permitFibre (finiteRel f) Y x ∧ permitFibre (finiteRel f) H x) ≤ q.p 0 := by
      rw [← Law.mass_single,← finite_first m]
      apply Law.mass_le
      intro x e
      have a : x.1 ≠ 2 := by simpa [finiteRel,sides,n] using e.1 y hy
      have b : x.1 ≠ 1 := (show x.1 ≠ 1 ∧ f (x.2,t.2) = true by
        simpa [finiteRel,sides,hh t ht] using e.2 t ht).1
      omega
    exact (o ‹P ≤ Q›).not_ge (g.shared.trans
      (mul_le_mul_of_nonneg_left d (zero_le_one.trans c)))
  exact aperture_no_low hp c u g.short w

end FormalResearch.Discrete.Paths.Fan
