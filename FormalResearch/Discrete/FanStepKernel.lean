import FormalResearch.Discrete.FanStepSlot

/-!
# The one-leaf extension kernel

A row with mass b is kept with probability min(1,b/p). After
retention draw the new leaf independently from its allowed set.
All prior correlations on the first d leaves are allowed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)}

def stepKeep (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (i : I)
    (z : Assignment 2 I V) := min 1 (rowMass p R (z 1 i)/P)

def stepKernel (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (i : I)
    (z : Assignment 2 I V) := restrictLaw (p 0) (fun y => hit R y (z 1 i))

omit [Fintype I] [DecidableEq I] in
theorem keep_nonneg (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (hp : 0 < P) (i : I)
    (z : Assignment 2 I V) : 0 ≤ stepKeep p R P i z :=
  le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le)

omit [Fintype I] [DecidableEq I] in
theorem kernel_bill (hp : 0 < P) (i : I) (z : Assignment 2 I V) (x : V) :
    P * (stepKeep p R P i z * (stepKernel p R i z).p x) ≤ (p 0).p x := by
  have t : P * stepKeep p R P i z ≤ rowMass p R (z 1 i) := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right t (Law.nn _ _)).trans ?_
  rw [rowMass,stepKernel,restricted_atom]
  split <;> simp [Law.nn]

def stepLaw (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (hp : 0 < P)
    (i j : I) (ν : Law (Assignment 2 I V)) :=
  (draw (tilt ν _ (keep_nonneg p R hp i)) (stepKernel p R i)).map
    (fun z => putLeaf j z.1 z.2)

theorem step_valid (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (v : ∀ z, 0 < ν.p z → fits (crop D J) R z)
    (u : 0 < ν.av (stepKeep p R P i)) (a : Assignment 2 I V)
    (ha : 0 < (stepLaw p R hp i j ν).p a) : fits D R a := by
  obtain ⟨⟨z,x⟩,h,rfl⟩ := (draw (tilt ν _ (keep_nonneg p R hp i))
    (stepKernel p R i)).preimage_pos (fun z => putLeaf j z.1 z.2) a ha
  obtain ⟨s,w⟩ := draw_pos.mp h
  obtain ⟨n,k⟩ := (tilt_pos u _).mp s
  have b : 0 < rowMass p R (z 1 i) := (div_pos_iff_of_pos_right hp).mp
    (k.trans_le (min_le_right _ _))
  have f := ((restrict_pos b x).mp w).2
  have old := v z n
  rw [← scan_parents] at old ⊢
  intro t y e
  rw [r.2.2] at e
  by_cases q : y ∈ insert j J
  · rw [if_pos q] at e
    obtain rfl := mem_singleton.mp e
    change hit R (Function.update (z 0) j x y) (z 1 t)
    rcases mem_insert.mp q with rfl|a
    · simpa using f
    rw [Function.update_of_ne (show y ≠ j by rintro rfl; exact hj a)]
    exact old t y (by rw [(smaller_star r g).2.2,if_pos a]; simp)
  simp [q] at e

theorem step_mass (hp : 0 < P) (u : 0 < ν.av (stepKeep p R P i))
    (T : Scope 2 I) (a : Assignment 2 I V) (j : I) :
    ν.av (stepKeep p R P i) * (stepLaw p R hp i j ν).mass (pin T a) =
      ν.av (fun z => stepKeep p R P i z *
        (stepKernel p R i z).mass (fun x => pin T a (putLeaf j z x))) := by
  rw [stepLaw,Law.mass_map,Law.mass,draw_av]
  rw [← Law.av_scale]
  apply Eq.trans (b := ∑ z, ν.av (stepKeep p R P i) *
    ((tilt ν _ (keep_nonneg p R hp i)).p z *
    (stepKernel p R i z).mass (fun x => pin T a (putLeaf j z x))))
  · apply sum_congr rfl
    intro z _
    rw [mul_left_comm]
    rfl
  apply sum_congr rfl
  intro z _
  rw [tilt,dif_pos u]
  dsimp only
  rw [← mul_assoc,mul_div_cancel₀ _ u.ne',mul_assoc]

theorem step_pin (hp : 0 < P) (u : 0 < ν.av (stepKeep p R P i))
    (T : Scope 2 I) (a : Assignment 2 I V) (j : I) :
    P^(if j ∈ T 0 then 1 else 0 : ℕ) *
      (ν.av (stepKeep p R P i) * (stepLaw p R hp i j ν).mass (pin T a)) ≤
      (if j ∈ T 0 then (p 0).p (a 0 j) else 1) * ν.mass (pin (withoutLeaf j T) a) := by
  conv_rhs => rw [Law.mass]
  rw [step_mass hp u,← Law.av_scale,← Law.av_scale]
  apply ν.av_le
  intro z
  by_cases h : pin (withoutLeaf j T) a z
  · by_cases s : j ∈ T 0
    · simp only [s,if_true,pow_one,h,leaf_pin,true_and,true_implies,Law.mass_single,mul_one]
      exact kernel_bill hp i z _
    simp only [s,if_false,pow_zero,one_mul,h,if_true]
    exact (mul_le_of_le_one_right (keep_nonneg _ _ hp _ _) (Law.mass_one _ _)).trans
      (min_le_left _ _)
  simp [leaf_pin,h,Law.mass,Law.av_const]

end FormalResearch.Discrete.Paths.Fan
