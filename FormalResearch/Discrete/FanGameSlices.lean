import FormalResearch.Discrete.FanApertureComplete

/-!
# Splitting a late neighborhood by low-degree earlier rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {s q : Law V} {B : V → Prop} {u : ℝ}

def gameSlice (R : (Fin 2 → V) → Prop) (B : V → Prop) (s : Law V) (y : V) :=
  s.mass fun x => B x ∧ R (sides x y)

theorem game_slice_split (R : (Fin 2 → V) → Prop) (B : V → Prop) (s : Law V) (y : V) :
    brushCol R s y = gameSlice R B s y + gameSlice R (fun x => ¬B x) s y := by
  unfold brushCol gameSlice Law.mass
  rw [← Law.av_add]
  congr 1
  ext x
  by_cases a : B x <;> simp [brushMark,a]

theorem game_slice_bound (R : (Fin 2 → V) → Prop) (B : V → Prop) (s : Law V) (y : V) :
    0 ≤ gameSlice R B s y ∧ gameSlice R B s y ≤ s.mass B :=
  ⟨Law.mass_nonneg _ _,s.mass_le (fun _ h => h.1)⟩

theorem game_slice_mean (h : ∀ x, B x → brushRow R q x ≤ u) (s : Law V) :
    q.av (gameSlice R B s) ≤ u*s.mass B := by
  let g := fun (x y : V) => @ite ℝ (B x ∧ R (sides x y)) (Classical.propDecidable _) 1 0
  change q.av (fun y => s.av (fun x => g x y)) ≤ _
  rw [← Law.av_comm s q g,Law.mass,← Law.av_scale]
  apply s.av_le
  intro x
  by_cases b : B x
  · simp [g,b]
    exact h x b
  simp [g,b,Law.av_const]

theorem game_bad_mass (hp : 0 < P) (pl : P < 1) (k : P*u ≤ 2*P-1)
    (h : ∀ x, B x → brushRow R q x ≤ u) (e : s.av (brushRow R q) = P) :
    s.mass B ≤ P := by
  have v : u < 1 := lt_of_mul_lt_mul_left (by linarith only [k,pl] : P*u < P*1) hp.le
  have g : s.av (brushRow R q) ≤ 1-(1-u)*s.mass B := by
    rw [Law.mass,← Law.av_scale]
    conv_rhs => lhs; rw [← s.av_const 1]
    rw [← Law.av_sub]
    apply s.av_le
    intro x
    by_cases b : B x
    · simp [b,h x b]
    simpa [b] using (brush_row (R:=R) q x).2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr v)
  linarith only [e,g,k]

end FormalResearch.Discrete.Paths.Fan
