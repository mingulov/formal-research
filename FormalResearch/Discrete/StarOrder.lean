import FormalResearch.Discrete.StarPlan
import FormalResearch.Discrete.ShadowBound

/-!
# Polynomial-size simple-graph witnesses

The order exponent is fixed before the length. The construction is
finite at each length: no supremum or asymptotic extremizer is used.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

def WitnessAtMost (r l B : ℕ) (s : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
    (∀ e ∈ G, e.card = r) ∧ Fintype.card W ≤ l^B ∧
    0 < edgeD r G ∧ edgeD r G < 1 ∧ 0 < cycleD r (l-2) G ∧
    cycleD r (l-2) G < edgeD r G ^ ((r:ℝ)*l + s)

theorem polynomial_witness (hr : 3 ≤ r) {s : ℝ} (hs : 0 ≤ s)
    (h : s < (((r-1)/2:ℕ):ℝ)*clockExcess) :
    ∃ B : ℕ, ∀ l : ℕ, 2 ≤ l → WitnessAtMost r l B s := by
  let d := (r-1)/2
  obtain ⟨B,hB⟩ := plan r d hr hs h
  refine ⟨B,?_⟩
  intro l hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨q,I,hI,N,ids,price⟩ := hB (m+2) hl
  let Q := shades r (m+2)
  have hQ : 2 ≤ Q := (shades_bounds hr hl).1
  let : NeZero Q := ⟨by omega⟩
  let : NeZero I := ⟨hI.ne'⟩
  let C := ZMod Q
  let J := ZMod I
  let f : Frame (r-3) d ((r-1)%2) := frame (by unfold d; omega)
  have ic : Fintype.card J = I := ZMod.card _
  have qc : Fintype.card C = Q := ZMod.card _
  have hw : Fintype.card (Dyed C J q) ≤ (m+2)^B := by
    rw [shade_order,qc,ic]
    exact N
  obtain ⟨G,hg,a,b⟩ := finite_shade f J C (r:=r) (by omega) m q (by
    rw [ic]; push_cast at ids; exact ids)
  rw [qc] at a b
  have pq : 0 < (Q:ℝ) := by positivity
  obtain ⟨x,xx⟩ := shades_margin hr hl
  have xp : 0 < 1-(r:ℝ)*r/Q := lt_of_lt_of_le (by norm_num) x
  have pp := (div_pos xp (show 0 < (Q:ℝ)*9^q by positivity)).trans_le a
  unfold WitnessAtMost
  rw [Nat.add_sub_cancel]
  refine ⟨Dyed C J q,inferInstance,inferInstance,G,hg,hw,pp,edgeD_lt hg (by omega),
    (shadow_bounds hr hg pp m).1,?_⟩
  have z := color_margin x pq xx hs (clock_margin (r:=r) (d:=d) pq price)
  rw [Nat.cast_mul] at z
  exact (b.trans_lt z).trans_le (Real.rpow_le_rpow
    (div_pos xp (show 0 < (Q:ℝ)*9^q by positivity)).le a (by positivity))

theorem polynomial_excess {s : ℝ} (hs : 0 ≤ s) :
    ∃ R : ℕ, 3 ≤ R ∧ ∀ r : ℕ, R ≤ r → ∃ B : ℕ, ∀ l : ℕ, 2 ≤ l → WitnessAtMost r l B s := by
  obtain ⟨R,a,b⟩ := threshold s
  exact ⟨R,a,fun r h => polynomial_witness (a.trans h) hs (b r h)⟩

end FormalResearch.Discrete.Tight.Star
