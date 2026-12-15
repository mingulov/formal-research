import FormalResearch.Discrete.FanContact

/-!
# A common upper profile for every width

Place the tangent through the exact right endpoint of the range.
The resulting bound depends on the earlier width through p^s.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


theorem contact_line (hd : 2 ≤ d) (pl : P < 1) :
    belowClip d P (1-deficit d P) (d*(pointAt d P)^(d-1)) := by
  let u := pointAt d P
  let D := ((d:ℝ)-1)*u^d
  let L := (d:ℝ)*u^(d-1)
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have up : 0 < u := (point_spec hd pl).1
  have n : 0 < D := mul_pos (sub_pos.mpr dp) (pow_pos up _)
  have l : L - P*D = 1 := by
    have e := (point_spec hd pl).2.2
    unfold touch at e
    unfold L D u
    linarith only [e]
  have e : 1-deficit d P = L-D := by
    change 1-((d:ℝ)-1)*(1-P)*u^d = L-D
    unfold D at *
    linarith only [l]
  rw [e]
  refine ⟨sub_le_self _ n.le,?_⟩
  intro x hx b
  change L-D+L*(x-1) ≤ _
  refine le_min ?_ ?_
  · have g := mul_le_mul_of_nonneg_left b n.le
    linarith only [g,congrArg (fun y : ℝ => y*x) l]
  have z := tangent up.le hx d
  have k : L*u = d*u^d := by
    rw [show L = d*u^(d-1) from rfl,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  change L*(x-u) ≤ _ at z
  unfold D
  linarith only [k,z]

theorem profile_upper (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    1-deficit d (P^s) ≤ inversePrice s d P :=
  price_from_line hs hd hp pl (contact_line hd (pow_lt_one₀ hp.le pl (by omega)))

theorem profile_chord (hd : 2 ≤ d) (pl : P < 1) :
    (1-deficit d P)*(1-P*pointAt d P) =
      1-pointAt d P+(1-P)*pointAt d P^d := by
  let u := pointAt d P
  have e := (point_spec hd pl).2.2
  change d*u^(d-1)-((d:ℝ)-1)*P*u^d = 1 at e
  have f := congrArg (fun y : ℝ => y*u) e
  rw [sub_mul,mul_assoc _ (u^(d-1)),← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ d)] at f
  change (1-((d:ℝ)-1)*(1-P)*u^d)*(1-P*u) = 1-u+(1-P)*u^d
  linarith only [congrArg (fun y : ℝ => y*(1-P)) f]

theorem deficit_bounds (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    0 < deficit d P ∧ deficit d P < 1 := by
  obtain ⟨a,b,_⟩ := point_spec hd pl
  have p := sub_pos.mpr pl
  have q := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  refine ⟨by unfold deficit; positivity,?_⟩
  have g : 0 < 1-pointAt d P+(1-P)*pointAt d P^d :=
    add_pos (sub_pos.mpr b) (by positivity)
  rw [← profile_chord hd pl] at g
  have t := (mul_le_of_le_one_right hp.le b.le).trans_lt pl
  exact sub_pos.mp (pos_of_mul_pos_left g (sub_nonneg.mpr t.le))

end FormalResearch.Discrete.Paths.Fan
