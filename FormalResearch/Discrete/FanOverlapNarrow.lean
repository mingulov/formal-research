import FormalResearch.Discrete.FanOverlapKeep

/-!
# Choosing the shared earlier sites before both columns
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

variable {α : ℝ}

def overlapNext (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P : ℝ) (b : ℕ) (S : Finset I) (u : I → V) :=
  overlapFilter (p 0) (overlapGood p R θ P b S u)

def overlapNarrow (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u : I → V) (y z : V) :=
  overlapStart p R θ P α a b S u *
    (overlapNext p R θ P b S u y * overlapNext p R θ P b S u z)

theorem overlap_narrow_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u : I → V) (y z : V) :
    0 ≤ overlapNarrow p R θ P α a b S u y z :=
  mul_nonneg (overlap_start_nn ..) (mul_nonneg (overlap_filter_nn ..) (overlap_filter_nn ..))

theorem overlap_narrow_site (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (θ P α : ℝ) (a b : ℕ) (S : Finset I) (u v : I → V) (y z : V)
    (eq : ∀ k ∈ S, u k = v k) :
    overlapNarrow p R θ P α a b S u y z = overlapNarrow p R θ P α a b S v y z := by
  have h : overlapGood p R θ P b S u = overlapGood p R θ P b S v := by
    funext r
    apply propext
    unfold overlapGood
    exact and_congr Iff.rfl (forall_congr' fun k =>
      forall_congr' fun hk => by rw [eq k hk])
  simp only [overlapNarrow,overlapStart,overlapKeep,overlapChance,overlapNext,h]
  rfl

theorem overlap_narrow_support (n : 1 ≤ a) (s : a ≤ b) (w : 0 < θ) (hp : 0 < P)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (α : ℝ) (S : Finset I) (u : I → V) (y z : V)
    (g : 0 < overlapNarrow p R θ P α a b S u y z) :
    overlapGood p R θ P a S u y ∧ overlapGood p R θ P b S u z := by
  have h := (strict_mul (overlap_start_nn ..)
    (mul_nonneg (overlap_filter_nn ..) (overlap_filter_nn ..))).mp g
  have c := (strict_mul (overlap_filter_nn ..) (overlap_filter_nn ..)).mp h.2
  have y₁ := overlap_filter_active c.1
  have z₁ := overlap_filter_active c.2
  exact ⟨⟨overlap_relax n s w hp y₁.1,y₁.2⟩,z₁⟩

theorem overlap_narrow_full (hp : 0 < P) (n : 0 < α)
    (h : 2*α*P^a ≤ overlapMoment p R θ P b S.card) (i j : I) :
    overlapAvg (fun k _ => p k) i j (overlapNarrow p R θ P α a b S) = 1 := by
  unfold overlapAvg
  rw [overlap_turn]
  refine Eq.trans ?_ (overlap_start_full hp n h)
  apply Law.av_congr
  intro u _
  unfold overlapNarrow
  have t := overlap_start_nn p R θ P α a b S u
  rcases t.eq_or_lt with z|z
  · simp [← z,Law.av_const]
  have g := (mul_pos n (pow_pos hp _)).trans_le (overlap_start_bound z)
  have f : (p 0).av (overlapNext p R θ P b S u) = 1 := overlap_filter_full g
  simp only [Law.av_scale,f,mul_one]

end FormalResearch.Discrete.Paths.Fan
